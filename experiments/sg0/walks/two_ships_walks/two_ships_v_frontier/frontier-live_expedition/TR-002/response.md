{
  "step": "TS-FRONTIER-002",
  "mode": "ATTACK",
  "parent_demand": "Construct a presentation-independent joint history kernel for four relational histories that remains positive and causal through first nonlinear back-reaction order O(G²), or isolate the narrowest obstruction.",
  "frontier": "D",
  "source_cards_used": ["K", "R"],
  "bindings_missing": [
    "Live repository bindings for Phi_1/Gamma_2/Xi were not fetched and are not needed for this finite algebraic obstruction.",
    "The D1 checker was not replayed; this test operates directly on the full Gram kernel rather than a compressed record."
  ],
  "premises": [
    "Use the two-level mediator with sequential controls U_ab = exp(-i b g Y) exp(-i a g X), Pauli X,Y, real g, c=cos g, s=sin g, and small nonzero g.",
    "The four history vectors are v_ab = U_ab |0>, with K_{h,h'}=<v_h|v_{h'}>; hence K is normalized, Hermitian, and positive semidefinite.",
    "Compare with the Card-K form K[ab,a'b'] = exp(i[(ab-a'b')Phi_s + (a'b-ab')Phi_a] - Gamma), where Gamma is real.",
    "Local history rephasings are quotiented out; only closed-cycle products of K and moduli are used for the obstruction.",
    "The O(g²) match recorded in TS-FRONTIER-001 is taken as the prior result and is not being challenged beyond its declared order."
  ],
  "claim": {
    "statement": "The exact finite two-level Gram kernel is not an exact instance of the Card-K form. The first failure is at O(g⁴): the Card-K four-cycle compatibility condition requires phi=2theta, while the exact toy has phi-2theta = -2 g^4 + O(g^6); its B-shift moduli also differ at O(g⁴). Thus only the O(g²) truncation agrees. The Gram data also do not establish retarded causality or environmental decoherence.",
    "status": "PROVED",
    "scope": "Exact finite four-history two-level model with no environment or spacetime; exact rejection of Card-K beyond O(g²). It neither refutes the O(g²) approximation nor tests any gravitational, continuum, or O(G²) model.",
    "evidence": "Direct evaluation of the four vectors, their Gram entries, closed-cycle products and moduli given in witness_or_certificate; the equality phi=2theta reduces to sin²g=0."
  },
  "witness_or_certificate": "Let c=cos g, s=sin g and u=s^2. Direct Pauli exponentials give v_00=(1,0), v_10=(c,-i s), v_01=(c,s), v_11=(c^2+i s^2, c s(1-i)). Hence K_00,10=K_00,01=K_01,11=c, K_00,11=K_10,01=c^2+i s^2=(1-u)+i u, and K_10,11=c(1+2 i u). Define theta=arg((1-u)+i u) and phi=arg(1+2 i u). For the cycles C1=K_00,10 K_10,01 K_01,00, C2=K_00,10 K_10,11 K_11,00, C3=K_00,01 K_01,11 K_11,00, their phases are theta, phi-theta and -theta. Card-K forces C1 and C2 to have equal phase, so phi=2theta modulo 2pi. For small nonzero g, tan(theta)=u/(1-u) and tan(phi)=2u; equality gives (1-u)/(1-2u)=1, hence u=0, contradiction. Equivalently phi-2theta=-2 g^4+O(g^6). Independently, Card-K requires the same Gamma_B for the B-only pairs (00,01) and (10,11), but |K_00,01|=c while |K_10,11|=c sqrt(1+4u^2), unequal for u>0. At first order, theta=g^2+2/3 g^4+O(g^6), phi=2g^2-2/3 g^4+O(g^6), Phi_s=Phi_a=-theta=-g^2+O(g^4), Gamma_A=Gamma_B=g^2/2+O(g^4), Gamma_AB=O(g^4). Thus the prior O(g²) agreement is confirmed, while exact compatibility fails first at O(g⁴).",
  "countermodel_or_test": "Test 1 is the exact cycle and modulus comparison above, which rules out every exact Card-K choice of Phi_s,Phi_a,Gamma, not merely the displayed small-g values. Test 2 shows why sequence order matters in this restricted model: if the two control unitaries commuted and v_ab=U^a V^b|0>, then K_10,11=<U0|UV0>=<0|V0>=c, whereas the toy gives c(1+2 i s^2); so no commuting additive factorization in the same Hilbert space exists. This excludes commuting product controls as a rival to the noncommutative toy, but it does not turn intervention order into retarded causal propagation: no time, light cone, metric, or spatially separated response operator exists here. Test 3 attacks the decoherence language: all deficits |K_hh'|<1 occur among pure unitarily prepared vectors in C². They are ray-overlap losses under a closed unitary construction, not trace-induced or irreversible decoherence. A dilation or a different operational record could change that interpretation unless an environment/tracing prescription is supplied.",
  "presentation_map": {
    "source": "Selected amplitudes v_ab in the two-level mediator space and intervention words U_ab.",
    "target": "The Gram kernel K, its local-U(1) rephasing orbit, its moduli, and its closed-cycle phase products.",
    "kind": "Finite Gram presentation followed by local phase quotient. Truncation to O(g²) is an approximation, not a presentation map.",
    "preserves": [
      "Hermiticity",
      "positive semidefiniteness",
      "diagonal normalization",
      "pairwise moduli",
      "closed-cycle phase products"
    ],
    "forgets": [
      "individual history phases",
      "choice of orthonormal mediator basis",
      "the intervention-order interpretation",
      "all metric, clock, spatial and causal data, which are absent"
    ]
  },
  "obstruction_before": [
    "The O(g²) match with Card-K did not test exact closure of the four-history family at higher order.",
    "The finite model has rank at most 2 and therefore cannot represent four independent history states.",
    "The pure-phase obstruction already excluded unit-modulus off-diagonals with a nonzero loop, but did not quantify the next-order Card-K mismatch.",
    "The previous model had no metric, retarded response, conserved source, or relational branch transport."
  ],
  "obstruction_after": [
    "Exact Card-K realization is impossible in this toy: phi-2theta=-2g^4+O(g^6), and the B-shift moduli differ at O(g^4). The O(g²) match cannot be promoted to an exact or composition-closed finite realization.",
    "The same Gram cycle also shows that an extra orientation/loop invariant or a larger kernel presentation is needed beyond Card-K's single loop parameter, unless one restricts to truncated perturbation theory.",
    "Pure-state ray overlap is not irreversible decoherence, and sequential noncommutativity is not yet retarded causal response.",
    "No gravitational self-coupling, stress-tensor conservation, Ward/Bianchi identity, regulator, counterterm, continuum domain, or relational clock/radar map has been supplied."
  ],
  "discharged_lifts": [
    "Proved that the exact two-level Gram cannot be written in Card-K form for any nonzero g, with failure first at O(g⁴).",
    "Verified that the prior O(g²) coefficient match survives unchanged and recorded the next nonzero invariant.",
    "Excluded commuting additive control unitaries in the same two-level presentation as a rival reproducing the asymmetric K_10,11 entry."
  ],
  "anticipated_lifts": [
    "Derive a family-level dual inequality or classification for normalized rank-2 PSD four-point Gram matrices relating cycle phase to unavoidable modulus loss; this would eliminate many mediator refinements at once.",
    "Move to a two-contour/Keldysh influence-functional presentation with explicitly distinct forward and backward legs, then recover the conserved-source retarded scalar or spin-2 kernel and identify which invariant corresponds to radiation or causal asymmetry.",
    "Couple the mediator to a nonlinear field model and compute the first O(g²) branch-dependent response, checking positivity, Ward/constraint identities, and counterterm dependence.",
    "Construct a relational clock/rod or radar observable for the four histories and test whether any Card-K cycle invariant is presentation-independent under nonlinear branch transport."
  ],
  "proof_debt": [
    "The O(g⁴) mismatch has not been connected to a gravitational counterterm, physical observable, or regulator-independent quantity.",
    "No proof yet excludes a higher-rank or environment-assisted model that reproduces the same O(g²) loop with smaller modulus loss.",
    "The status of Gamma as physical decoherence requires a declared tracing/intervention map and a purity invariant.",
    "No retarded commutator, source conservation, radiation, or light-cone condition is present in the toy.",
    "No nonlinear gravitational or O(G²) coefficient has been derived; the two-level model is only a finite checkpoint.",
    "No relation to the D1 projection controls or actual Phi_1/Gamma_2/Xi obstruction functional has been bound or used.",
    "Exact composition beyond first order remains unproved; the test diagnoses failure rather than constructing the minimal replacement family."
  ],
  "basin_break": {
    "old": "Matching a finite two-level Gram to the Card-K ansatz order by order through O(g²).",
    "new": "Separating exact cycle compatibility from low-order matching, and demanding a family-level invariant or a genuinely causal representation before accepting the finite model as structural evidence.",
    "reason": "The exact toy already reveals an O(g⁴) loop and modulus mismatch and supplies no spacetime causality; further same-order expansion would refine the basin without resolving these structural failures."
  },
  "domain_candidate": {
    "owner": "Finite-history Gram models constrained to the Card-K form",
    "result": "Exact Card-K compatibility is impossible for the two-level four-history toy; agreement holds only to O(g²).",
    "status": "PROVED"
  },
  "method_candidate": {
    "name": "Four-cycle and modulus compatibility test for a four-history kernel",
    "input": "Four normalized history vectors v_ab, their Gram matrix K, and closed-cycle products modulo local U(1) rephasing.",
    "output": "Cycle phase invariants and modulus comparisons that reject or constrain a proposed Card-K or quadratic-Gamma representation.",
    "preconditions": [
      "Known history indexing a,b in {0,1}",
      "Normalized positive-semidefinite Gram matrix",
      "Declared local history rephasing quotient",
      "Declared Card-K ansatz if that ansatz is being tested"
    ],
    "failure_witness": "The two-level model with v_ab above gives phi-2theta=-2g^4+O(g^6) and |K_10,11| != |K_00,01| for g≠0, whereas Card-K requires equality.",
    "candidate": true
  },
  "antibody_candidate": {
    "trigger": "Claiming an exact or family-level K-card realization from an O(g²) match, or interpreting ray-overlap deficits as physical decoherence without a tracing prescription.",
    "counterexample": "The exact two-level Gram has nonzero four-cycle discrepancy phi-2theta approximately -2g^4 and unequal B-shift moduli while consisting solely of pure unitarily prepared vectors.",
    "scope": "Exact Card-K and quadratic-Gamma representations of four-history Gram data; does not exclude general non-Card-K kernels, Keldysh functionals, or models with a declared environment.",
    "candidate": true
  },
  "lfir_signature": {
    "types_hash_pending": true,
    "shape": "Finite_history_Gram -> local_U1_quotient -> closed_cycle_phase_and_moduli -> compatibility_obstruction",
    "required_bindings": [
      "Card-K pair-phase formula",
      "exact two-level history vectors",
      "cycle invariant convention",
      "Gamma modulus convention"
    ]
  },
  "next_step": {
    "demand": "Perform the mandatory ASCEND move after the exact O(g⁴) counterexample, without further refining the same O(g²) expansion.",
    "options": [
      "Derive a family-level dual certificate for normalized rank-2 four-point Gram matrices bounding modulus loss versus cycle phase, testing whether the O(g²) Card-K behavior is forced or accidental.",
      "Change representation to a two-contour/Keldysh influence functional with explicit retarded source response and conserved source, then identify the exact invariant corresponding to the Card-K loop.",
      "Work backward from the weak-field conserved-source benchmark and relational clock/radar data to determine which four-history cycle, if any, is an operational observable independent of gauge and branch coordinate choices."
    ],
    "chosen": "Derive the family-level Gram invariant bound first, because it can eliminate an entire class of mediator models at once and decides whether the O(g²) Card-K fit has any rigidity before introducing field-theoretic structure.",
    "reason": "The exact finite counterexample is a boundary test, not a gravitational result. A family-level invariant can determine whether single-mediator refinements are all forced to fail and can guide which representation is worth importing next.",
    "context_cards": ["K", "R"],
    "next_triplet": null
  },
  "verdict": "advance",
  "check": null
}