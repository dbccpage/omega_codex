{
  "step": "TS-FRONTIER-011",
  "mode": "ATTACK",
  "parent_demand": "Construct, or prove impossible under precisely stated premises, a presentation-independent dynamical comparison calculus recovering relational clocks/causal ordering/gravitational self-coupling, quantum interference/probabilities/noncommuting comparison-response, classical action plus quantum repair, nonlinear shared histories under back-reaction, and the forced/free/empirical/incompatibility distinction.",
  "frontier": "A",
  "source_cards_used": ["K"],
  "bindings_missing": [
    "The actual Phi_1/Gamma_2/Xi definitions and comparison complex (d0,d1,w,norm) remain UNBOUND.",
    "No presentation-independent relational transport between histories with different metrics or branch anchors is bound.",
    "No physical constraint/observable algebra, conserved-source weak-field benchmark, or nonlinear O(G^2) response is bound."
  ],
  "premises": [
    "Finite labeled four-history complex H={00,01,10,11} with Hermitian K, K_ii=1, positive edge moduli, and U(1) phases modulo 2pi.",
    "The declared decoherence law is Gamma_ij=(a_i-a_j)^2 Gamma_A+(b_i-b_j)^2 Gamma_B+(a_i-a_j)(b_i-b_j)Gamma_AB, with all pair rates required nonnegative.",
    "The attack takes Phi_a=0 and Phi_s=0, so the witness is real; modulo-2pi cycle issues are absent.",
    "Exact rational arithmetic is used by hand; no Lean compilation, Nano/host check, or independent code replay was performed.",
    "Diagonal unitary rephasing acts by congruence K -> D_chi K D_chi^dagger and preserves Hermiticity, moduli, determinant, and PSD status."
  ],
  "claim": {
    "statement": "The Gamma_AB=0 normalized Gram/PSD criterion does not extend to Gamma_AB != 0. In the declared real-phase four-history family there is an exact rational K with all pair rates nonnegative, all 1x1, 2x2, and 3x3 principal minors strictly positive, yet full determinant negative, so K is not PSD. The previously proved Gamma_AB=0 theorem and its modulo-2pi phase quotient are not refuted.",
    "status": "PROVED",
    "scope": "The explicit real-phase K4 family with pairwise Gamma_ij >= 0 and Gamma_AB != 0. It refutes any unconditional extension of the Gamma_AB=0 PSD test or any test checking only proper principal minors. It does not claim a physical spacetime, relational transport, weak-field gravity, or regulator theorem.",
    "evidence": "Set x=1/2, y=1/4, z=15/2, Phi_a=Phi_s=0, Gamma_A=log 2, Gamma_B=log 4, Gamma_AB=log(2/15). Then Gamma_01=Gamma_23=log 4, Gamma_02=Gamma_13=log 2, Gamma_03=log(16/15), and Gamma_12=log 60, all nonnegative. The resulting K is displayed in the witness. Its proper principal minors are positive: every 2x2 minor is positive because all edge moduli are at most 15/16, and its four 3x3 principal minors are 2489/3600 (twice) and 11/256 (twice). Its determinant is -1351/921600 < 0. The old Gamma_AB=0 expressions would instead give d3=45/64 and F=2025/4096, both positive, showing that blindly reusing them also fails."
  },
  "witness_or_certificate": "Ordering vertices as 00,01,10,11, the exact Hermitian matrix is K=[[1,1/4,1/2,15/16],[1/4,1,1/60,1/2],[1/2,1/60,1,1/4],[15/16,1/2,1/4,1]]. All entries are real, all diagonal entries are 1, and all off-diagonal moduli are below 1. The four 3x3 principal minors are: det K_{012}=det K_{123}=2489/3600>0 and det K_{013}=det K_{023}=11/256>0. For the full determinant, permute the two pairs to [00,11,01,10] and use the simultaneous +/- basis. The two 2x2 blocks have determinants E=1351/960 and O=-1/960, so det K = -1351/921600. Since one principal minor is negative, K is not positive semidefinite. All cycle phases are zero, so no modulo-2pi ambiguity enters. Diagonal unitary rephasing cannot alter the determinant or PSD status.",
  "countermodel_or_test": "The matrix above is the principal countermodel: it satisfies every pairwise and three-history positivity check but fails four-history Gram positivity. It does not overturn the prior Gamma_AB=0 theorem, under which this matrix is outside scope. Bounded rival controls were retained: (i) a finite K4 U(1)-connection plus finite local noise can reproduce phase/modulus data for many PSD kernels but supplies no metric, clock, conserved source or radiation; (ii) a finite-dimensional direct unitary can generate any chosen pure Gram matrix; (iii) a classical mixture of phase vectors also decomposes any PSD Gram matrix. None is an unrestricted oracle, and none resolves the negative-determinant witness because both quantum Gram and classical-mixture kernels are PSD. Thus even PSD phase records would not by themselves select a gravitational mediator or Hamiltonian, while the present witness rules out those realizations for this K. An unrestricted oracle remains outside the declared finite-resource intervention test and cannot be excluded by these records alone.",
  "presentation_map": {
    "source": "Normalized Hermitian K4 influence/Gram candidate with pair rates Gamma_A,Gamma_B,Gamma_AB and phases modulo 2pi.",
    "target": "Exact rational matrix K and its complete principal-minor certificate.",
    "kind": "Counterexample evaluation, not a presentation equivalence, parameter limit, approximation, or physical transport.",
    "preserves": [
      "Diagonal normalization and Hermiticity",
      "Edge moduli and cycle-phase quotient data",
      "PSD status under diagonal unitary rephasing",
      "Pairwise nonnegativity of all Gamma_ij"
    ],
    "forgets": [
      "Any assertion that the Gamma_AB=0 d3/F inequalities suffice for Gamma_AB != 0",
      "Any claim that 3x3 principal-minor positivity guarantees Gram positivity",
      "Physical metric, causal order, conserved source, radiation, regulator and nonlinear back-reaction data"
    ]
  },
  "obstruction_before": [
    "Previous obstruction_after at TS-FRONTIER-010 carried local finite K4 quotient and Gamma_AB=0 PSD results but left general Gamma_AB != 0 positivity, composition/refinement, physical transport, weak-field radiation, O(G^2), regulator, constraint algebra, ANA-301 and dynamical selection unresolved.",
    "It was unknown whether all proper principal-minor tests could control the Gamma_AB != 0 extension."
  ],
  "obstruction_after": [
    "New exact obstruction: the Gamma_AB=0 PSD criterion cannot be extended to Gamma_AB != 0; an exact rational K has all proper principal minors positive and full determinant negative.",
    "No general necessary-and-sufficient PSD or positive-extension theorem is established for the Gamma_AB != 0 family with arbitrary phase and decoherence.",
    "No composition/refinement/restriction theorem is proved for general decohered or twisted kernels; only the prior rank-one pure-phase case is proved.",
    "No physical presentation-independent relational transport, material clock/rod/radar identification, or branch-dependent metric transport exists.",
    "No checked conserved-source weak-field spin-2 action/response, radiation, causal asymmetry, retarded commutator, light-cone condition or Ward/Bianchi identity is supplied.",
    "No O(G^2) branch-dependent metric/causal response coefficient, counterterm, regulator, EFT-versus-UV distinction, or finite-regulator constraint algebra is supplied.",
    "ANA-301 Fisher-repair selection-or-failure and higher-dimensional rigidity remain unresolved.",
    "Bounded rival elimination and actual dynamical selection remain incomplete; common phase or PSD records do not select a Hamiltonian or mediator.",
    "Phi_1/Gamma_2/Xi remain UNBOUND as an obstruction vector."
  ],
  "discharged_lifts": [
    "L11-PSD-NONEXT: refuted unconditional extension of the Gamma_AB=0 PSD criterion to Gamma_AB != 0 by an exact rational four-history counterexample.",
    "L11-CHECK-GAUGE-MOD2PI: checked that the witness has zero cycle holonomy, is diagonal-rephasing invariant, and therefore cannot be repaired by gauge choice or a 2pi phase convention."
  ],
  "anticipated_lifts": [
    "L12-ASCEND: move from the finite K4 record kernel to a two-contour conserved-source weak-field action/response representation with apparatus, radiation and causal-asymmetry obligations.",
    "L13-RELATIONAL: construct explicit relational branch transport using material clocks/rods/gauge dressings or a declared diffeomorphism-invariant integrated functional before identifying branch labels.",
    "L14-GENERAL-POSITIVITY: if needed later, establish a family-level dual or full spectral criterion for Gamma_AB != 0 with arbitrary phases and refinement, without presenting it as physical dynamics.",
    "L15-RIVAL-SELECTION: specify bounded direct-interaction, U(1)-connection and classical-mixture rivals and the additional interventions needed to separate them."
  ],
  "proof_debt": [
    "No host/Nano computation and no Lean compilation; the determinant and principal-minor calculations are hand-exact and check=null.",
    "No general PSD/positive-extension criterion for Gamma_AB != 0, arbitrary phases, zero edge moduli, or decohered/twisted refinements.",
    "No presentation-independent branch transport between different metrics and no physical clock/rod/radar or diffeo/gauge dressing.",
    "No checked conserved-source weak-field spin-2 action/response benchmark with apparatus and local rephasings quotiented out.",
    "No retarded/radiative causal asymmetry, retarded commutator, light-cone condition or Ward/Bianchi identity in a continuum model.",
    "No O(G^2) nonlinear branch-dependent causal/metric response coefficient.",
    "No regulator, counterterm, renormalization, or EFT-versus-UV-completion distinction.",
    "No constraint/observable algebra with ordering terms, structure functions, gauge transformations and regulator.",
    "No ANA-301 scope resolution, continuum Fisher variation, or higher-dimensional rigidity theorem.",
    "No uniquely selected Fisher-type quantum repair and no proof of failure conditions.",
    "No compatible quantum/relativistic prediction for the same nonlinear shared histories under back-reaction.",
    "No bounded-rival elimination selecting dynamics, Hamiltonian, mediator, or repair.",
    "Phi_1/Gamma_2/Xi remain UNBOUND and their naive weight norms are not presentation-independent.",
    "Infinite/transfinite quotient and nonlinear post-processing debts from earlier records remain active."
  ],
  "basin_break": null,
  "domain_candidate": null,
  "method_candidate": {
    "name": "Complete principal-minor cross-decoherence witness",
    "input": "Normalized Hermitian K4 with declared pairwise Gamma rates and phases; exact rational edge moduli when testing.",
    "output": "A conclusive PSD failure certificate when any principal minor, here the full determinant, is negative despite positivity of all smaller principal minors.",
    "preconditions": [
      "Exact Hermiticity and diagonal normalization",
      "All principal minors included, not just one square",
      "Phases interpreted modulo 2pi and diagonal rephasing quotient accounted for"
    ],
    "failure_witness": "The present matrix has every proper principal minor positive but determinant -1351/921600, showing that a 3x3-only or d3/F-only test does not prove PSD.",
    "candidate": true
  },
  "antibody_candidate": {
    "trigger": "Claiming the Gamma_AB=0 PSD formula, or positivity of only 2x2 and 3x3 principal minors, suffices after allowing Gamma_AB != 0.",
    "counterexample": "x=1/2, y=1/4, z=15/2, Phi_a=Phi_s=0: K=[[1,1/4,1/2,15/16],[1/4,1,1/60,1/2],[1/2,1/60,1,1/4],[15/16,1/2,1/4,1]], with all proper principal minors positive and det K=-1351/921600<0.",
    "scope": "Real-phase normalized K4 kernel with pairwise nonnegative Gamma_ij. Not a counterexample to the declared Gamma_AB=0 theorem and not a physical spacetime countermodel.",
    "candidate": true
  },
  "lfir_signature": {
    "types_hash_pending": true,
    "shape": "Normalized K4 Hermitian kernel with cross-decoherence; principal-minor PSD obstruction certificate and bounded direct-interaction/classical-mixture controls.",
    "required_bindings": [
      "All pairwise Gamma_ij nonnegative",
      "All principal minors evaluated",
      "Cycle phases modulo 2pi",
      "Explicit declaration of physical versus finite-record scope"
    ]
  },
  "next_step": {
    "demand": "Step 12 ASCEND: leave the finite K4 refinement basin and adopt a representation capable of carrying conserved-source weak-field response, radiation/causal asymmetry and apparatus data while retaining the new principal-minor obstruction as a local consistency check.",
    "options": [
      "ASCEND to the two-contour conserved-source weak-field spin-2 action/response benchmark with apparatus, including source conservation and causal asymmetry.",
      "ASCEND to explicit material-clock/rod or gauge-dressing relational transport between different branch histories before defining any global K.",
      "ASCEND to a family-level spectral/dual positivity theorem for Gamma_AB != 0 with composition, refinement and phase controls."
    ],
    "chosen": "ASCEND to the two-contour conserved-source weak-field spin-2 benchmark with apparatus, and place the finite K4 principal-minor test only as a local four-history consistency check.",
    "reason": "The attack closes the naive Gamma_AB != 0 extension and finite-K4 principal-minor basin enough to force a representation change; the weak-field two-contour route directly addresses the privileged conserved-source, radiation, causal-asymmetry and self-coupling debts rather than refining the finite matrix.",
    "context_cards": ["K"],
    "next_triplet": null
  },
  "verdict": "advance",
  "check": null
}