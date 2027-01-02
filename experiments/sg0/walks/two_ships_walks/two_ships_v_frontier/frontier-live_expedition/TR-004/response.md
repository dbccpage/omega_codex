{
  "step": "TS-FRONTIER-004",
  "mode": "CONSTRUCT",
  "parent_demand": "Construct, or prove impossible under stated premises, a presentation-independent dynamical comparison calculus recovering relational clocks, causal/gravitational response, quantum interference/probabilities, action/repair, nonlinear shared histories, and forced versus free/empirical structure.",
  "frontier": "A",
  "source_cards_used": ["R"],
  "bindings_missing": [
    "Xi is not supplied in the bound sources; d0, d1, and the weight w in the displayed Phi_1 and Gamma_2 formulas are not bound to a concrete comparison complex here, so no Phi_1/Gamma_2/Xi value is computed. None is needed for the set-level quotient theorem."
  ],
  "premises": [
    "X and Q are sets, q:X->Q is any map, and Q0:=q(X). When q is surjective one may take Q0=Q.",
    "A partial move is a pair (D_m,m) with D_m subset X and a total map m:D_m->X.",
    "A partial map \\bar m:Q0 -> Q0 is said to descend m through q when q(m(x))=\\bar m(q(x)) for every x in D_m and q(x) lies in dom(\\bar m) exactly when x lies in D_m.",
    "A current demand d on X factors through q when q(x)=q(x') implies d(x)=d(x'). This condition is independent of descent of future moves.",
    "No topology, measurable structure, operator domain, Hilbert structure, metric, gauge group, or physical state space is assumed in this step."
  ],
  "claim": {
    "statement": "Let q:X->Q and let m:D_m->X be a partial move. There exists a partial map \\bar m on Q0=q(X) descending m through q, with exact domain, if and only if: (E) D_m is q-saturated, D_m=q^{-1}(q(D_m)); and (O) q(m(x))=q(m(x')) whenever x,x' in D_m and q(x)=q(x'). Under these conditions \\bar m is unique, has domain q(D_m), and is given by \\bar m(q(x))=q(m(x)). Consequently the failure certificate is a pair x,x' with q(x)=q(x') for which either exactly one is in D_m, or both are in D_m and q(m(x)) != q(m(x')). Also, if m and n each descend, then their partial composition descends to the corresponding composition.",
    "status": "PROVED",
    "scope": "Exact set-level partial-map quotient theorem and its composition corollary. It establishes necessary and sufficient descent conditions, not that any physical projection, relational branch identification, future demand, or nonlinear quantum kernel satisfies them.",
    "evidence": "Direct necessity/sufficiency proof included in witness_or_certificate. The examples below show that current-demand factorization plus either condition alone does not suffice."
  },
  "witness_or_certificate": "Proof. Necessity: suppose \\bar m descends m. If x in D_m and q(x')=q(x), then q(x) is in dom(\\bar m); exact domain therefore gives x' in D_m. Hence D_m is q-saturated. If x,x' in D_m with q(x)=q(x'), then q(m(x))=\\bar m(q(x))=\\bar m(q(x'))=q(m(x')), proving (O). Sufficiency: by (O), define \\bar m(q(x)):=q(m(x)) for x in D_m. If q(x)=q(x') with both in D_m, (O) makes this well-defined. Condition (E) says q(y) is in q(D_m) exactly when y in D_m, so dom(\\bar m)=q(D_m) has the required exactness. The descent equation is immediate. Uniqueness follows because every element of Q0 has the form q(x), and q is onto Q0. Failure certificate: requiring (E) on every fiber fails exactly when one member of a fiber is enabled and another disabled; requiring (O) fails exactly when two enabled members of one fiber map to different q-classes. Composition: if q(m(x))=\\bar m(q(x)) and q(n(y))=\\bar n(q(y)) on their exact domains, then for x in D_m with m(x) in D_n, q(x) is in dom(\\bar m) and \\bar m(q(x))=q(m(x)) is in dom(\\bar n). Conversely these domain memberships force x in D_m and m(x) in D_n by the two saturation conditions. Hence the composite domain is q-saturated and q(n(m(x)))=\\bar n(\\bar m(q(x))), so the composite descends to \\bar n o \\bar m.",
  "countermodel_or_test": "Small witnesses against weakened hypotheses, each with current demand d=q factoring through q. Enabledness witness: X={0,1,2}, Q={A,B}, q(0)=q(1)=A, q(2)=B; D_m={0,2}, m(0)=2, m(2)=0. Then 0 and 1 have the same current record, but only 0 is enabled, so (E) fails while (O) holds vacuously. Output witness: X={0,1,2}, Q={A,B}, q(0)=q(1)=A, q(2)=B; D_m=X and m(0)=0, m(1)=2, m(2)=2. Domain saturation holds, but q(m(0))=A != B=q(m(1)), so (O) fails. Thus neither current-demand factorization nor either condition alone establishes descent. No countermodel to the stated equivalence was found; the proof is algebraic.",
  "presentation_map": {
    "source": "A set X with quotient map q:X->Q and partial move m:D_m->X, together with any factorization-compatible current demand d.",
    "target": "The restricted presentation Q0=q(X) with the unique partial move \\bar m:q(D_m)->Q0 when descent conditions hold.",
    "kind": "Set-level partial-map quotient/descent; many-to-one and not invertible.",
    "preserves": [
      "enabled versus disabled status across every q-fiber when (E) holds",
      "the output q-class of every enabled move when (O) holds",
      "composition of descended partial moves",
      "compatibility with any separately factoring demand d"
    ],
    "forgets": [
      "all distinctions inside q-fibers",
      "fiber-level interleavings that are not representable by the quotient",
      "all topological, measurable, dynamical, causal, and quantum structure, which are not in this theorem"
    ]
  },
  "obstruction_before": [
    "Factorization of a current demand through q did not by itself determine whether a partial future move descends.",
    "No single exhaustive failure certificate was recorded for enabledness versus output mismatch.",
    "Composition closure of descended partial moves was not stated.",
    "Phi_1/Gamma_2/Xi obstruction values remained unbound for this projection question."
  ],
  "obstruction_after": [
    "Descent is now characterized by exactly two fiber conditions: domain saturation and fiber-constant output.",
    "Failures are certified by a same-q pair with different enabledness or different output q-classes.",
    "Composition of descended partial moves is closed.",
    "Current-demand factorization remains explicitly independent of future-move descent; witnesses prove it cannot replace (E) or (O).",
    "No theorem yet supplies the quotient q for physical/relational histories, handles a universal family of future interventions, or proves finite closure for that family.",
    "No topology, measurable selection, domain/adjoint condition, gauge transport, or quantum positivity is addressed.",
    "Phi_1/Gamma_2/Xi still cannot be evaluated on a physical comparison complex."
  ],
  "discharged_lifts": [
    "Proved necessary and sufficient quotient conditions for a single partial move.",
    "Proved uniqueness and exact-domain characterization under q-saturation.",
    "Proved composition closure for descended partial moves.",
    "Constructed finite witnesses separating current-demand factorization, enabledness saturation, and output constancy."
  ],
  "anticipated_lifts": [
    "Characterize, for a declared family of partial moves, the coarsest quotient or greatest bisimulation under which every move is deterministic and enabledness-preserving; restrict to finite state families first.",
    "Replace sets by structured presentations with declared transport, domains, and restrictions, proving which parts of the quotient theorem survive measurability, topology, or operator domains.",
    "Connect the family quotient to the observation-closure plateau criterion and bind actual d0,d1,w,d corresponding to Phi_1/Gamma_2/Xi before evaluating an obstruction vector.",
    "Prove a physical-history version for branch-dependent relational data, including how interventions change enabledness when q itself is allowed to depend on an earlier move."
  ],
  "proof_debt": [
    "The theorem is set-level only; no measurable, Borel, smooth, operator-domain, or quantum-positivity version is proved.",
    "No greatest quotient/coarsest bisimulation theorem for arbitrary move families is proved here.",
    "The condition is pointwise over X; it does not bound which future intervention family can be checked finitely or establish an all-future guarantee from a finite plateau.",
    "No construction identifies the relevant q for relational histories, gauge orbits, or branch-dependent metrics.",
    "Composition closure assumes each constituent move already descends; it does not make changes of quotient or time-dependent presentations descend.",
    "The witnesses establish logical independence only and are not physical countermodels.",
    "Phi_1/Gamma_2/Xi remain unbound on a physical comparison complex."
  ],
  "basin_break": {
    "old": "Treating current-demand factorization as evidence that projections remain adequate under later interventions.",
    "new": "Testing future-move descent by exact fiber saturation and fiber-constant output, with a same-q pair as the obstruction certificate.",
    "reason": "The theorem and witnesses separate present record sufficiency from continuation-safe projection. This explicit distinction prevents a static factorization from being promoted to an intervention-independent quotient."
  },
  "domain_candidate": {
    "owner": "ANA-021-PROJ-OBS quotient/descent layer",
    "result": "Exact set-level conditions for partial-move descent, same-fiber failure certificates, and composition closure.",
    "status": "PROVED"
  },
  "method_candidate": {
    "name": "Partial-move descent test",
    "input": "A map q:X->Q and a partial move m:D_m->X, with Q restricted to q(X).",
    "output": "Either the unique descended partial move on Q0=q(X), or a pair (x,x') with q(x)=q(x') certifying enabledness or output failure.",
    "preconditions": [
      "X and D_m are specified sets and m is defined on all of D_m.",
      "The exact-domain convention for partial maps is declared."
    ],
    "failure_witness": "The two three-point examples above: (0,1) has equal q-value while only 0 is enabled in the first; both are enabled and map to different q-classes in the second.",
    "candidate": true
  },
  "antibody_candidate": {
    "trigger": "A claim that factorization of a current demand through q, or matching current readouts, is enough to descend all later interventions through the same q.",
    "counterexample": "The enabledness witness with q(0)=q(1) but D_m containing 0 and not 1.",
    "scope": "Set-level partial moves with exact enabledness; weaker operational notions require their own stated semantics.",
    "candidate": true
  },
  "lfir_signature": {
    "types_hash_pending": true,
    "shape": "Set-level partial-map quotient: q:X->Q, D_m subset X, m:D_m->X; required conditions E (q-saturation) and O (output constancy on q-fibers of D_m).",
    "required_bindings": [
      "q and its restricted codomain q(X)",
      "the partial domain D_m and map m on D_m",
      "an operational interpretation of exact enabledness"
    ]
  },
  "next_step": {
    "demand": "Attack the exact descent choices: determine whether exact domain equality is too strong when only reachable histories or partial/randomized interventions are compared, while preserving a stated operational quotient.",
    "options": [
      "Test replacement of exact domain saturation by implication only on reachable or continuous trajectories, and exhibit a concrete counterexample showing whether the weakened quotient loses control of enabledness.",
      "Test stochastic or nondeterministic quotient moves that match transition probabilities/records without a deterministic descent map, and record whether they evade the pair certificate by replacing it with a kernel-level test.",
      "Test a two-step presentation where q changes after an intervention, checking whether composition through different quotients requires a transport map stronger than the single-q theorem."
    ],
    "chosen": "Test stochastic or nondeterministic quotient moves as the strongest rival: they may reproduce all current q-records without a unique descended partial map, so the exact theorem must be bounded against that alternative.",
    "reason": "The deterministic set theorem is established. The next adversarial step should challenge its exact-enabledness and deterministic-output assumptions rather than repeat the same proof.",
    "context_cards": ["R"],
    "next_triplet": null
  },
  "verdict": "advance",
  "check": null
}