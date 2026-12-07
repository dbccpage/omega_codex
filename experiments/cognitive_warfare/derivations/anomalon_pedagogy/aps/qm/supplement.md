# From signed edge records to Everett — mathematical companion

**Recovered provisional draft;** finite calculations are checked separately from source approval.

Optional mathematics for [the five posts](threads.md) and [plain-language companion](companion.md). Public posts require only arithmetic and proportions. This supplement makes the assumptions visible; it is not a derivation of quantum theory from a triangle.

Status vocabulary: **computed** means the displayed finite example was independently recomputed by `dag/derivations/anomalon_pedagogy/aps/check_examples.py`; **source-reported formal** means the pinned upstream note cites a declaration; **replayed** here refers to Python checks in [the receipt](../review/upstream_receipt.json). No upstream Lean kernel replay is claimed. **Admitted** is an assumption; **open** is an unfulfilled obligation.

The pinned [math note](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/0e085235d693fb1dd1960a8467da6953ea94a658/atlas/papers/everett_mw/everett_from_weights_math_only.md) and [assessment](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/0e085235d693fb1dd1960a8467da6953ea94a658/atlas/papers/everett_mw/refuting_everett_assessment.md) supply proof references, not blanket certification of their prose.

## S0 — Carrier, edge convention and observable

Prerequisite: none. Let vertices be0,1,2 and oriented edges(01,12,02). A real edge record is delta=(delta01,delta12,delta02). For vertex heights f,

`d f = (f1-f0, f2-f1, f2-f0)`.

These signed differences reverse sign on reversing an edge; Euclidean lengths do not. The chosen incidence structure is supplied. Loop closure is the identity `(df)01+(df)12-(df)02=0`, not a general conservation law. Adding one constant to all heights preserves differences. Obligation: any physical use must identify what the vertices, observations and allowed corrections mean.

## S1 — The exact l1 repair witness

Prerequisite:S0. Define `Phi1(delta)=inf_f sum_e |delta_e-(df)_e|`. For delta=(1,1,0), write residual r=delta-df. Then

`r01+r12-r02=2`, so `sum |r_e| >= |r01+r12-r02| = 2`.

Taking f=(0,1,2) yields r=(0,0,-2); taking f=(0,1,0) yields r=(0,2,0). Both attain2. This is a complete proof for the stated triangle and real, unrestricted corrections; the displayed witnesses are integral as well. It does not establish a sector decomposition or universal physical action. Computed independently with exact arithmetic and a finite witness grid; the lower-bound argument, not the grid, establishes the real infimum. The upstream LP additionally checks other orientation conventions.

## S2 — Normalization is an admitted bridge

Prerequisite:S1. Given a nonzero vector of **admitted nonnegative sector scores** s, put `w_i=s_i/sum_j s_j`. Example s=(3,1) gives w=(3/4,1/4); s=(6,2) gives the same result. Zero total is undefined and must be rejected. Negative signed residuals cannot be treated directly as probabilities.

The maps from residuals to sectors and scores, and from normalized weights to outcome probabilities, are additional assumptions. An amplitude lift `c_i=sqrt(w_i) exp(i theta_i)` reproduces the weights but leaves phases undetermined. Choosing the Born exponent2 is not forced by normalization: for z=(1,2), normalized absolute values give(1/3,2/3), while normalized squares give(1/5,4/5). Upstream1.5 explicitly admits this boundary. Obligation: justify the physical bridge independently.

## S3 — A report that cannot predict a mixer

Prerequisite:S2. Admit complex two-component amplitudes and the normalized mixer

`H=(1/sqrt(2)) [[1,1],[1,-1]]`.

Let `c+=(1,1)/sqrt(2)` and `c-=(1,-1)/sqrt(2)`. Both have component squared magnitudes(1/2,1/2), but `Hc+=(1,0)` and `Hc-=(0,1)`. Thus no function of that initial weight report alone can reproduce this readout for every preparation. Computed.

Source-reported formal: `InterferenceNonDescent.mix_separates`, `no_descent_through_fiber`; `ReportFiberDescent.unique_decoder_iff` expresses the general fiber-constancy condition. The cited integer witness uses unnormalized outputs(2,0)/(0,2) and squares(4,0)/(0,4); those4s are not probabilities. Obligation: report loss does not uniquely select complex quantum theory.

## S4 — Amplitude, phase and basis

Prerequisite:S3. With normalized pure c=(sqrt(w1),exp(i theta)sqrt(w2)), the same H gives

`P_A=1/2 + sqrt(w1*w2) cos(theta)`, `P_B=1-P_A`.

For balanced weights, theta=0,pi/2,pi gives P_A=1,1/2,0. The initial path measurement remains50:50. Global phase changes no prediction; relative phase can change a later measurement. Source-reported formal: `Superposition.beam_splitter_interference_expansion`, `InterferenceDeficit.deficit_eq_cross_term`; the numerical identities were replayed. Complex amplitudes, unitary evolution, and the specified measurement/Born map are admitted machinery.

A pure qubit ray has two real parameters and can be represented on the Bloch sphere; a mixed state lies in the ball. This is state space, not a literal spatial mesh. A geometric phase for a specified cyclic pure-state ray path is minus half the oriented solid angle modulo2pi in the usual spinor convention; a physical phase also includes the dynamical part. Berry's original adiabatic setting has further hypotheses. These qualifications repair Lesson001.81–83; geometric phase is not needed by the five posts. [Berry1984](https://michaelberryphysics.wordpress.com/wp-content/uploads/2013/07/berry120.pdf).

## S5 — Records and unequal priors

Prerequisite:S4. Admit normalized pure record states E0,E1 and a joint state

`Psi=a|0>E0+b|1>E1`, `gamma=<E0|E1>`, `|a|^2+|b|^2=1`.

Tracing out the record gives diagonal weights and off-diagonal entry `a conjugate(b) conjugate(gamma)`. After a balanced recombiner and a scanned relative phase,

`V=2 sqrt(w1*w2)|gamma|` and, for these pure records, `D=sqrt(1-4*w1*w2*|gamma|^2)`.

For w=(.9,.1), gamma=1, the extrema are.8 and.2, V=.6,D=.8; optimal which-path guessing success is(1+D)/2=.9. The prior itself helps guessing. For balanced weights and gamma=.5, extrema.75 and.25 give V=.5. The shortcut `V=|gamma|` requires balanced paths. Mixed/noisy cases need the appropriate inequality, not this equality. [Englert1996](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.77.2154). Computed and upstream boundary tests replayed. A human observer is not an assumption.

## S6 — Local decay, sorting, reversal and deletion

Prerequisite:S5. Admit `K0=diag(1,3/5)`, `K1=diag(0,4/5)`; their adjoint products sum to identity. Starting with all entries of rho equal1/2, the off-diagonal sequence is `1/2,3/10,9/50,27/250`, and P_A is `1,.8,.68,.608`. Computed with exact Fractions.

This channel has a joint unitary dilation `I2 direct-sum [[3/5,-4/5],[4/5,3/5]]` with a fresh environment in state0 each step. Thus the local decay is compatible with universal unitary evolution. Upstream tests verify the dilation on a matrix basis and distinguish reversing all records from resetting them. Source-reported formal `FiniteQFTAndGravity.phase_damping_coherence_three_steps` is narrower than a test of collapse.

For balanced orthogonal markers, measuring the marker in its +/- basis gives conditional screen probabilities `(1+cos(theta))/2` and `(1-cos(theta))/2`, each subset with probability1/2. Their weighted sum stays1/2. Sorting existing results does not signal backward in time. Deleting a classical file is not U inverse. Obligation: an experiment claiming fundamental nonunitarity must exclude ordinary environmental and technical explanations.

## S7 — Relative states

Prerequisite:S5–S6. With an orthonormal outcome/observer-record basis, write `Psi=sum_i c_i |i>|E_i>`. Conditional on a nonzero branch i, the normalized relative environmental vector is `(c_i/|c_i|)|E_i>`, equivalent as a ray to E_i. The phase factor is absent in the source's literal normalized-vector equality unless a phase convention is chosen.

Everett retains the joint state and its unitary evolution. Modern decoherence accounts motivate approximate stable record structures, not a unique count of exact permanent worlds. A reduced diagonal density matrix alone does not choose a single global outcome. [Everett1957](https://journals.aps.org/rmp/abstract/10.1103/RevModPhys.29.454), [Zurek2003](https://arxiv.org/abs/quant-ph/0105127). Obligation: connect the record account to experienced uncertainty and the empirical probability rule.

## S8 — Weights versus counting

Prerequisite:S7. Rational weights p_i/D can be represented by p_i equal cells out of D. Splitting an outcome of weight.9 into nine labels of weight.1 leaves its total.9 unchanged. This is a construction given weights, not a derivation of them.

The pair `(5+sqrt(5))/10,(5-sqrt(5))/10` sums to1 and solves `5x^2-5x+1=0`. The rational-root theorem leaves candidates±1,±1/5, none of which is a root. Hence neither weight equals a finite integer ratio. Source-reported formal `RationalSector.rational_finegraining_exists` checks the rational construction; `witness_poly_has_no_candidate_rational_root` checks the candidates. The upstream note says the rational-root theorem step is imported, not formalized there. The numerical finite search is not an irrationality proof.

This defeats naive exact branch counting, not Everett. [Wallace2009](https://arxiv.org/abs/0906.2718) develops a conditional decision-theoretic argument. The pinned assessment's field-classification B2 items1–4 remain an argument sketch; its conjugate-field witness is computed, not a complete classification theorem. Obligation: defend the applicable rationality, branching-indifference/measurement-neutrality and field/order assumptions rather than asserting Born is automatic or always circular.

## S9 — Fix the prediction map before comparing interpretations

Prerequisite:S7–S8. Let Pred(model,experiment,observer rule) be a probability distribution. If two accounts give identical Pred on every admitted experiment, those experiments do not discriminate them. This is conditional on the full domain and selection rule; it is not evidence all interpretations agree.

The same Bell vector can be expanded in the00/11 basis or the++/-- basis. That algebra does not refute an Everett account where environmental dynamics selects useful approximate records. Computed basis identity. Obligation: specify the branch/record criterion and the scope of the empirical-equivalence claim.

## S10 — What a competitor must supply

Prerequisite:S9. A collapse proposal needs explicit dynamics/parameters and a discriminating closed-system prediction with noise controls. An observer-selection proposal needs a defined kernel and a test of its implications. A formal criticism needs the exact assumptions and a counterexample satisfying them. A competing ontology needs a fair comparison at equal predictive/evidential scope.

No new experimental result, comprehensive interpretation theorem, or novelty/priority claim is established here. The retained receipt reports seven historical upstream Python commands; those commands were not rerun for this restoration. The newly run APS finite checks are the current local calculation evidence. The two artifact narratives have been adapted rather than certified wholesale.
