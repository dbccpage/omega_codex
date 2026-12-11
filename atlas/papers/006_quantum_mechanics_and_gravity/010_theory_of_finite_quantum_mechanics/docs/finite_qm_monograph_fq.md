# Finite quantum mechanics

This monograph recomposes the finite reconstruction. It is one text. The old paper trees stay behind it as sources, cited by path, and are not copied forward.

The finite core is ℓ1 probability on a declared finite carrier. The line Born value versus Born uniqueness is drawn before any ontology. Measurement is measurement as idempotent conditioning of nonnegative weights. Superposition is superposition as quotient-fiber phase over that weight report. Interference is interference as a non-ℓ1 cross term. Entanglement, on the claim that is proved here, is entanglement as a separability obstruction on a declared product. The finite path-sum is one transport step of a weighted kernel. CPTP enters only as a column-stochastic population shadow of a declared finite channel. Mermin–Peres contextuality is a finite obstruction in parity. The firewall sentence is: structure does not mint authority. Hilbert space stays a representation, and it is not ontology.

Continuum path integrals, continuum unitary dynamics, continuum QED, continuum QCD, and quantum gravity are not derived. Interpretations are not derived. Each headline claim below carries one type tag: derived, imported, conditional, mechanized, scope-fence, or Q-quarantine.

Squaring the amplitudes `(3, 4)` is the ℓ1 re-encoding once the weights are the squares. What forces the squaring is a separate question. FQ-SELECTOR records a paper route on two Gaussian-integer sectors: a common mixer factor, a relative quarter-turn, and an all-triples interference law. That route is conditional. Its Lean mechanization is open. The warrant for the all-triples law is the unpaid question in FQ-I3-DEBT. The Stage 08 Sylvester classification is a different statement and is not this route.

A result has force only on terms: what the parties share for the result to count. The terms of each claim are named in Holds on. There is no outside viewer who can close the list.

The single machine-readable graph is `docs/sources/fq_derivation_dag.json`. Its nodes are these claim ids. It does not contain an edge that identifies the inert mark `<>` with Difference joined with Structure. That refusal is FQ-INERT. The shape of a node (id, type, status, source, edges) is an adapted idea from the Omega Codex derivation graph, not a copy of that graph. Imagined and owed nodes of that graph are not treated as proved.

## How a claim is read

Each claim has five fields: Statement, Type, Holds on, Source, Witness. A countermodel, when one is recorded, says which inference it blocks.

## Claims

### FQ-INERT

- Statement: The two-character mark `<>` is an inert inscription. It can be supplied or mentioned. It has no object-language job as an operator, a state, or a difference. No claim in this monograph identifies it with Difference joined with Structure. The pre-genesis reading found no derivation from the mark to that joined root, and this graph records the gap by having no edge between them.
- Type: scope-fence
- Holds on: terms: two host records, kept as two records until a later term map exists.
- Source: `pre-deletion qm archive: docs/theory_of_finite_qm.md`, heading "TFQ-0000 Inert inscription <>", quote "No child may identify the mark with Difference joined with Structure." Adapted idea, same refusal: `dag/derivations/01_pregenesis/tfq_0000_inert_inscription.md` and `tfq_0001_gap_between_and_difference_joined_with_structure.md`.
- Witness: Lean declaration `inertMarkFence` (a fence marker, not a theorem). The DAG has no identification edge.
- Countermodel: A synonym rewrite of `<>` into Difference joined with Structure is the inference this fence blocks. The source calls that route a gap.

### FQ-L1

- Statement: Let the sector weights `w_γ` be nonnegative and not all zero, with total `W = Σ w_η`. The ℓ1 probability is `P(γ) = w_γ / W`. For a finite amplitude vector the same law is the sum of squared moduli in the denominator: the numerators `a²` and `b²` rebuild that total. On the integers `(3, 4)` the squares are `9` and `16` and the total is `25`, so the normalized ratios are `9/25` and `16/25`. The repair residuals `Phi_1` and `Gamma_2` do not supply these weights. FQ-WEIGHT-GAP records that gap. FQ-SELECTOR is a later conditional route, and it starts only after a Gaussian carrier and its operations are declared.
- Type: mechanized
- Holds on: terms: a finite index and nonnegative weights already supplied. The weights are data. This claim does not select a state space.
- Source: `pre-deletion qm archive: 003_quantum_foundations/qm_020_born_normalization_and_conditional_hilbert_lift.md`, "Main result (informal)": the finite normalized weight law is already fixed once the weights are supplied. Also `pre-deletion qm archive: 006_finite_qm/finite_quantum_mechanics.md`, the weighted ℓ1 quotient, which "does not by itself select complex scalars, positivity, inner products".
- Witness: Lean `l1_total_is_sum_of_born_values` states `P(3²) = 9/25` and `P(4²) = 16/25`. Rust `born_l1_reencoding`.

### FQ-BORN-VALUE

- Statement: The Born value of a finite vector is the ℓ1 re-encoding of its squared moduli. An optional lift `c_γ = √w_γ e^{iθ_γ}` reproduces the same weights through `|c_γ|² = w_γ`. That is a redundant encoding of the ℓ1 profile. It is not a uniqueness theorem.
- Type: mechanized
- Holds on: terms: the same supplied nonnegative weights as FQ-L1, plus an optional phase label that the value does not read.
- Source: `pre-deletion qm archive: 003_quantum_foundations/qm_020_born_normalization_and_conditional_hilbert_lift.md`, Theorems 1 and 4: "Born normalization is therefore a redundant encoding, while Born uniqueness (the quadratic form) requires separately imported Hilbert/projection assumptions".
- Witness: Lean `born_value_reencoding_3_4`. Rust `born_l1_reencoding` on `(3, 0)` and `(4, 0)` returns `9/25` and `16/25`.

### FQ-BORN-UNIQ

- Statement: Uniqueness of the quadratic Born form is conditional on imported Hilbert, projection, and Gleason-type hypotheses. Additive ℓ1 weights do not force that quadratic form. This monograph does not prove uniqueness. FQ-SELECTOR is a different conditional route, on a declared Gaussian carrier with a mixer, a quarter-turn, and an all-triples law. It does not discharge this uniqueness claim.
- Type: conditional
- Holds on: terms: a separately imported representation packet. Without that packet the uniqueness claim has no force.
- Source: `pre-deletion qm archive: 003_quantum_foundations/qm_020_born_normalization_and_conditional_hilbert_lift.md`, the nonclaim box and Theorem 6 fence. Also `pre-deletion qm archive: 003_quantum_foundations/204_born_uniqueness_import_boundary/born_uniqueness_import_boundary.md`: "Honesty: does not derive continuum QM or mint authority."
- Witness: Lean `bornUniquenessConditional` (marker, not a theorem).
- Countermodel: The normalization identity of FQ-L1 is the obstruction to reading uniqueness off additivity. The source names this the OracleNeeded firewall for quadratic uniqueness.

### FQ-HILBERT

- Statement: Hilbert data in this reconstruction is a representation of already supplied finite weights, on a declared sector basis. It is not ontology. The optional lift lives in that representation. No source used here constructs infinite-dimensional Hilbert space from a finite presented carrier, and this claim does not do so either.
- Type: derived
- Holds on: terms: a declared finite basis and the weight report of FQ-L1. Ontology is not one of those terms.
- Source: `pre-deletion qm archive: 003_quantum_foundations/qm_020_born_normalization_and_conditional_hilbert_lift.md`: "Authority Firewall: representation ≠ ontology". `pre-deletion qm archive: 003_quantum_foundations/qm_060_superposition_as_the_quotient_fiber.md`: the phase content is "in the declared sector basis" and "not an ontology of physical phase". `pre-deletion qm archive: 003_quantum_foundations/qm_090_interpretations_as_authority_shadows.md`: the paper "does not promote Hilbert-space representation ... into ontology."
- Witness: Lean structure `HilbertRep`, marker `stated:hilbert-representation`. The structure has a dimension field and no ontology field.

### FQ-SUP

- Statement: Relative to a declared sector basis, the phase content of a superposition is the fiber of the phase-blind ℓ1 quotient over the diagonal weights. Two lifts with the same amplitudes and different phase labels have the same Born pair. The phase is invisible to that report. This does not select a circle group.
- Type: mechanized
- Holds on: terms: the declared basis and the Born pair of FQ-BORN-VALUE.
- Source: `pre-deletion qm archive: 003_quantum_foundations/qm_060_superposition_as_the_quotient_fiber.md`: "the phase content of a superposition is the fiber of the phase-blind L1 quotient over the diagonal weights".
- Witness: Lean `phase_invisible_to_born`.

### FQ-INT

- Statement: Interference is the coherent sum `|Σ c_s|²`, which is not a function of the ℓ1 weights `|c_s|²`. For real amplitudes `1` and `1`, the coherent weight is `4` and the ℓ1 sum of squares is `2`. For `1` and `-1`, the ℓ1 sum is again `2` and the coherent weight is `0`. The cross term is the difference.
- Type: mechanized
- Holds on: terms: two declared paths and their amplitudes. The ℓ1 weights are the diagonal report, not the mixture.
- Source: `pre-deletion qm archive: 003_quantum_foundations/qm_061_interference_as_the_non_l1_resource.md`: "no function of the L1 weights determines interference", with the `(1,1)` / `(1,-1)` witness. The same note imports the `C` / `U(1)` carrier and does not derive it.
- Witness: Lean `interference_not_l1`. Rust `two_path_interference`.
- Countermodel: The pair of configurations with equal ℓ1 data and unequal coherent sums blocks the inference that interference is classical diagonal bookkeeping.

### FQ-MEAS

- Statement: For nonnegative weights and a declared event `S` with positive sector mass, the conditioned weights are the indicator of `S` times the weights, then normalized by that mass. The mask is idempotent: conditioning twice is conditioning once. A zero sector mass is undefined. No missing state is manufactured.
- Type: mechanized
- Holds on: terms: nonnegative weights on a shared finite carrier, and a declared event of positive mass.
- Source: `pre-deletion qm archive: 003_quantum_foundations/qm_021_measurement_update_as_idempotent_conditioning.md`, "Proposition (Finite conditioning and compatible composition)": `C_S(C_S(w)) = C_S(w)` when the sector mass is positive, and conditioning is undefined at zero sector mass.
- Witness: Lean `conditioning_mask_idempotent`. The mask form is the linear indicator; the source separates it from the normalized retraction and shows both idempotent in this model on their domain.

### FQ-LUDERS

- Statement: Idempotent conditioning of diagonal weights does not derive the Lüders update `P_S ρ P_S`. Inside a sector with two or more outcomes, the Lüders instrument and the fully dephased instrument can share the outcome probability and the support and still differ on coherence inside the sector.
- Type: scope-fence
- Holds on: terms: a declared multi-outcome sector. The instrument that keeps that coherence is not fixed by FQ-MEAS.
- Source: `pre-deletion qm archive: 003_quantum_foundations/qm_021_measurement_update_as_idempotent_conditioning.md`, qualification 3: "Idempotence Does Not Derive the Quantum Lüders Update".
- Witness: Lean `ludersFence`.
- Countermodel: The two selective updates in that qualification block the inference from idempotent conditioning to the Lüders rule.

### FQ-ENT

- Statement: On a declared finite product, a nonnegative joint table factors through its marginals exactly when the product defect vanishes. For a `2×2` pure amplitude matrix the same test is the determinant: `[[1,1],[0,0]]` factors, and `[[1,0],[0,1]]` does not. The second matrix is the obstruction. The determinant is a test on a pure amplitude matrix. A population table is a different reading, recorded in FQ-POP-TABLE.
- Type: mechanized
- Holds on: terms: a declared finite product of two index sets, not an unspoken tensor of all density operators.
- Source: `pre-deletion qm archive: 003_quantum_foundations/qm_071_entanglement_as_a_separability_obstruction.md`, "Theorem (Exact Independence Diagnostic)": the ℓ1 product defect vanishes if and only if the table is the marginal product.
- Witness: Lean `product_factors_and_bell_does_not`. Rust `factors_on_declared_product`.

### FQ-SEP-FULL

- Statement: Exclusion from one declared catalogue of product generators is not membership failure in the convex hull of every product density operator. The general separability problem on that larger set is not decided here.
- Type: scope-fence
- Holds on: terms: the catalogue has to be named. An unnamed "all product states" is a different claim.
- Source: `pre-deletion qm archive: 003_quantum_foundations/qm_071_entanglement_as_a_separability_obstruction.md`: "To show that P-nonseparability does not imply quantum entanglement, we present an exact rational counterexample." The same paper says it does not solve the general separability problem.
- Witness: Lean `fullSeparabilityFence`.
- Countermodel: The rational counterexample in that section blocks the upgrade from a catalogue obstruction to quantum entanglement.

### FQ-PATH

- Statement: On a finite weighted graph, a one-step path sum is the sum over single edges of weight times amplitude. That sum equals the kernel action on the state. The swap kernel sending `(1, 0)` to `(0, 1)` is the worked step. The source's n-step statement, that the path sum is the matrix power, is the same identity iterated; this mechanization is the one-step case.
- Type: mechanized
- Holds on: terms: a finite edge list with integer weights and a state of the same dimension.
- Source: `pre-deletion qm archive: 003_quantum_foundations/qm_031_finite_path_sum_as_graded_transport.md`: the n-step propagator is the matrix power, and the one-step recurrence is `(M^{n+1})(b|a) = Σ_c M(b|c) (M^n)(c|a)`.
- Witness: Lean `path_sum_step_eq_kernel`. Rust `path_sum_step` and `kernel_action`.

### FQ-PATHINT

- Statement: The continuum path integral is not this finite path-sum. The measure on path space and its convergence are an imported analytic lift. They are not derived from the graded transport.
- Type: scope-fence
- Holds on: terms: the finite kernel of FQ-PATH. Continuum path space is not among those terms.
- Source: `pre-deletion qm archive: 003_quantum_foundations/qm_031_finite_path_sum_as_graded_transport.md`, "0. Scope fences": "Not the continuum path integral."
- Witness: Lean `continuumPathIntegralFence`.
- Countermodel: A finite matrix power is the obstruction to reading a continuum path integral off FQ-PATH.

### FQ-CPTP

- Statement: After a declared input and output basis, and after only the output diagonal is read, a finite channel's population shadow is the matrix `K(γ'|γ) = Σ_k |⟨γ'|A_k|γ⟩|²`. When the Kraus family resolves the identity, each column sums to `1`. The shadow is column-stochastic. On two levels the identity channel has shadow columns `(1,0)` and `(0,1)`, and the swap channel has shadow columns `(0,1)` and `(1,0)`. Column sums equal to one do not by themselves say that the family resolves the identity. FQ-CHANNEL-ISO records that gap.
- Type: mechanized
- Holds on: terms: a declared finite Kraus family that resolves the identity. The population shadow is then column-stochastic. The acceptance test requires the gram to be the identity.
- Source: `pre-deletion qm archive: 003_quantum_foundations/qm_082_channels_as_stochastic_kernels_and_the_cptp_lift.md`: a finite-dimensional CPTP channel "induces a column-stochastic population shadow" and "this shadow records population transport only".
- Witness: Lean `population_shadow_columns` states the identity columns `((1, 0), (0, 1))` and the swap columns `((0, 1), (1, 0))`. Rust `channel_population_shadow`.

### FQ-CPTP-LIFT

- Statement: Complete positivity, coherence transport, and the Kraus–Choi–Stinespring equivalence are an imported lift. The column-stochastic shadow does not determine the full channel and does not select the trace norm.
- Type: imported
- Holds on: terms: an already declared channel interface. The shadow's terms are narrower.
- Source: `pre-deletion qm archive: 003_quantum_foundations/qm_082_channels_as_stochastic_kernels_and_the_cptp_lift.md`: "Complete positivity and coherence transport are the licensed lift, not forced by the classical kernel." The trace-norm note in `qm_080_cptp_trace_norm_geometry_and_quantum_dual_witnesses.md` says CPTP monotonicity does not select the trace norm alone.
- Witness: Lean `cptpLiftImport`.

### FQ-MERMIN

- Statement: The Mermin–Peres square gives nine observables and six contexts. Over the field with two elements, each observable sits in one row context and one column context, so every value assignment has even total parity. The quantum sign target has odd parity on the last context and even parity on the other five. That target is not in the image of the context map. This is a finite obstruction. It does not mint a physical theory. In this project the sign target is supplied, and the proved fact is the parity obstruction. The nine operators and the product signs that produce that target are the imported parent FQ-MERMIN-OPS.
- Type: mechanized
- Holds on: terms: the six context parities and the declared sign vector `(0,0,0,0,0,1)`.
- Source: `pre-deletion qm archive: 003_quantum_foundations/qm_120_mermin_peres_contextuality_cochain_obstruction.md`: `ℓ A = 0` and `ℓ(s) = 1`, so `s` is not in the image of `A`. AuthorityEffect on that paper is None.
- Witness: Lean `no_noncontextual_assignment`.
- Countermodel: Any even-parity assignment blocks a noncontextual value map onto that sign vector.

### FQ-UNITARY

- Statement: Continuum unitary dynamics is imported. Discrete stochastic steps on a finite graph produce integer matrix powers. A continuous one-parameter unitary group needs a continuous time line, a Hermitian generator, and a differentiability structure that the finite graph does not supply.
- Type: imported
- Holds on: terms: those three imported pieces. Finite path-sum terms do not include them.
- Source: `pre-deletion qm archive: 003_quantum_foundations/211_continuous_unitary_dynamics_and_l1_to_qm_synthesis/continuous_unitary_dynamics_and_l1_to_qm_synthesis.md`, "Theorem 1.1 (Unitary Dynamics Import Boundary)".
- Witness: Lean `continuumUnitaryImport`.

### FQ-QED

- Statement: Continuum QED is not derived in this reconstruction. External coefficients and the continuum measure stay imports. The finite monograph does not produce quantum electrodynamics.
- Type: imported
- Holds on: terms: external field data, not the finite weight carrier.
- Source: `pre-deletion qm archive: docs/theory_of_finite_qm.md`: "Continuum QED, continuum QCD, and continuum quantum gravity are not derived here." The stub `pre-deletion qm archive: 003_quantum_foundations/050_dirac_equation_admission/dirac_equation_admission.md` says it "does not derive continuum QM, physical dynamics, or authority."
- Witness: Lean `qedImport`.

### FQ-QCD

- Statement: Continuum QCD is not derived here. A rational formula or a finite grid witness, where one appears in the older notes, does not derive the continuum Yang–Mills theory.
- Type: imported
- Holds on: terms: external continuum data. The finite carrier does not include the mass gap.
- Source: `pre-deletion qm archive: docs/theory_of_finite_qm.md`: "Continuum QED, continuum QCD, and continuum quantum gravity are not derived here."
- Witness: Lean `qcdImport`.

### FQ-QG

- Statement: Loop quantum gravity and continuum quantum gravity are not reconstructed. Finite holonomy labels and a Regge-style deficit can be recorded as kinematical shadows. They are not a derivation of the continuum theory, and they do not supply empirical probabilities.
- Type: scope-fence
- Holds on: terms: finite holonomy or triangulation labels, when those labels are actually declared. Continuum spacetime metric identification is not included.
- Source: `pre-deletion qm archive: 003_quantum_foundations/110_loop_quantum_gravity_kinematical_shadows/loop_quantum_gravity_kinematical_shadows.md`: "NOT a reconstruction of LQG kinematics, NOT a re-derivation of LQG". The same continuum refusal is in `theory_of_finite_qm.md`.
- Witness: Lean `quantumGravityFence`.

### FQ-INTERP

- Statement: Copenhagen, Everett, many-worlds, Bohm, and related readings are authority shadows over a finite packet. They are routed to Level Q. They are not theorems of the finite calculus, and the calculus does not adjudicate them into ontology.
- Type: Q-quarantine
- Holds on: terms: the finite operational packet only. An interpretation becomes testable on those terms only when it adds a packet-distinguishable claim. That extra claim is not supplied here.
- Source: `pre-deletion qm archive: 003_quantum_foundations/qm_090_interpretations_as_authority_shadows.md`, "Level Q boundary": interpretation surplus is "quarantined frontier probes" and "is not an authority terminal". `pre-deletion qm archive: 003_quantum_foundations/qm_091_deutsch_everett_wolfram_promotion_error.md` isolates the promotion error. `qm_020` quarantines branch-localization and many-worlds remarks as conjectures.
- Witness: Lean `interpretationQuarantine`.

### FQ-FIREWALL

- Statement: Structure does not mint authority. A derived finite certificate — a weight law, a cross term, a product defect, a path step, a column-stochastic shadow, a parity obstruction — can be checked and still grant no authority. The typed refusal returns no authority token from a structure certificate, whether or not the certificate is marked derived.
- Type: mechanized
- Holds on: terms: a structure certificate presented for review. An authority decision is a separate act and is not a field of that certificate.
- Source: `pre-deletion qm archive: 003_quantum_foundations/qm_091_deutsch_everett_wolfram_promotion_error.md`: `StructureDerived(F,c)` does not imply `IsAuth(t)`, and "formal coherence does not imply world authority". The same non-implication is the load-bearing line of `qm_090`. `qm_031` records "Mints no authority."
- Witness: Lean `structure_does_not_mint_authority`. Rust `authority_from_structure`.

### FQ-WEIGHT-GAP

- Statement: The repair residuals `Phi_1` and `Gamma_2` do not supply ℓ1 sector weights. In FQ-L1 the weights enter as declared mass. Once a Gaussian carrier and the mixer and quarter-turn are declared, FQ-SELECTOR is a conditional route to a weight function. That route starts from those declared operations. It is a different starting point from the residuals.
- Type: scope-fence
- Holds on: terms: the residual pair `Phi_1`, `Gamma_2` as repair data, kept separate from a declared weight list.
- Source: `dag/derivations/07_l1_emergence/tfq_0005_declared_l1_sector_weights.md`, status GAP: no source read for the existing derivation graph derives L1 sector weights from the Phi1 and Gamma2 residual, and weights enter as declared mass. Companion: `dag/derivations/07_l1_emergence/tfq_0354_do_not_derive_declared_l1_sector_weights_from_the_phi1_and_gamma2.md`, status GAP: any selector remains extra data.
- Witness: Lean `weightGapFence`.
- Countermodel: Reading a weight function off `Phi_1` and `Gamma_2` is the inference this fence blocks.

### FQ-MIXER

- Statement: On two Gaussian-integer sectors `(a, b)`, the mixer is `H(a, b) = (a + b, a - b)`. The hypothesis used by FQ-SELECTOR is that this mixer multiplies a nonnegative rational readout by one common positive factor `c`. The hypothesis is assumed when that route is invoked. This claim does not derive the hypothesis.
- Type: conditional
- Holds on: terms: a declared two-sector Gaussian-integer carrier and one positive factor shared by every input.
- Source: Paper route recorded in this monograph. The Stage 08 note `dag/derivations/08_l1_to_l2/der_12310_gaussian_quadratic_selector.md` studies a different mixer question, separable Sylvester weight-keeping, and is not this hypothesis.
- Witness: Lean `mixerHypothesis`.

### FQ-QUARTER

- Statement: The relative quarter-turn is `S(a, b) = (a, i b)`. The hypothesis used by FQ-SELECTOR is that `S` preserves the readout. This claim does not derive the hypothesis.
- Type: conditional
- Holds on: terms: the same two-sector carrier as FQ-MIXER, with the quarter-turn acting in the second sector only.
- Source: Paper route recorded in this monograph. DER-12310 records a quarter-turn that selects the isotropic norm inside its own classification, and that note says cross-sector additivity is not obtained from `H_2` weight-keeping alone.
- Witness: Lean `quarterHypothesis`.

### FQ-I3-LAW

- Statement: For a readout `F`, the third-order interference on an additive triple is `I_3(F) = F(x+y+z) - F(x+y) - F(x+z) - F(y+z) + F(x) + F(y) + F(z)`. The hypothesis used by FQ-SELECTOR is that `I_3(F)` vanishes on every triple of additive path increments. This claim does not derive the hypothesis. The participant warrant for ranging over every triple is FQ-I3-DEBT.
- Type: conditional
- Holds on: terms: an arbitrary nonnegative rational readout on the two-sector lattice, and the class of all additive triples.
- Source: Paper route recorded in this monograph. The archived control that checks a restricted family is cited under FQ-I3-DEBT.
- Witness: Lean `i3LawHypothesis`.

### FQ-SELECTOR

- Statement: Let `F` be any nonnegative rational readout on two Gaussian-integer sectors with `F(1, 0) > 0`. Assume FQ-MIXER, FQ-QUARTER, and FQ-I3-LAW. The paper argument concludes that the common factor is `c = 2` and that `F(a, b) = k(|a|² + |b|²)`. Additivity across the two sectors is part of that conclusion. The third-order law makes the two-path cross term bilinear. Applying the mixer twice doubles the input and fixes the scale. The relative quarter-turn eliminates cross-sector terms, and mixing forces both sectors to share one coefficient. Lean mechanization of this classification is open. The route does not discharge FQ-BORN-UNIQ, and it is not the separable Sylvester classification of DER-12310.
- Type: conditional
- Holds on: terms: the three hypotheses above, a nonnegative rational readout, and `F(1, 0) > 0`.
- Source: Paper argument stated with this claim. Distinguished from `dag/derivations/08_l1_to_l2/der_12310_gaussian_quadratic_selector.md` and from the upstream module `fm/lean/Math/WitnessedDifference/GaussianQuadraticSelector.lean`, which are not a mechanization of this statement.
- Witness: Lean `selectorPaper` (a marker, not a theorem).
- Countermodel: FQ-RIVAL is the readout that survives the two gates and matches the squared-modulus total on every single-sector input, and fails `I_3` on the triple `(1,0)`, `(0,1)`, `(0,i)`.

### FQ-I3-DEBT

- Statement: The open question is what a participant can actually do with three paths that warrants the all-triples law in FQ-SELECTOR. The archived control `sorkin_selection` checks `I_3` on declared triples inside a restricted polynomial family, and inside that family the vanishing holds exactly when the coefficient `beta` is `0`. FQ-SELECTOR ranges over arbitrary readouts on an infinite two-sector lattice. The passage from the restricted family to that arbitrary-readout law is unpaid.
- Type: scope-fence
- Holds on: terms: the participant's operations on three paths have to be named before the all-triples law has force. The polynomial-family control does not name them.
- Source: `atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/code/python/quadratic_readout_control.py (relocated from archived atlas/archive/quantum_like_files/code/quadratic_readout_control.py)`, function `sorkin_selection`, lines 93–123. The handoff named `atlas/archive/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/code/python/quadratic_readout_control.py`; that path is not the file read here.
- Witness: Lean `i3DebtFence`.
- Countermodel: FQ-RIVAL separates the gate laws from the all-triples law. The seventh reading is where the squared-modulus total and the competitor part company.

### FQ-RIVAL

- Statement: Drop FQ-I3-LAW. The competitor readout, the largest absolute value among `2 Re(conj(a) b)`, `2 Im(conj(a) b)`, and `|a|² - |b|²`, survives the mixer and the quarter-turn and agrees with the squared-modulus total on every single-sector input. On the paths `x = (1, 0)`, `y = (0, 1)`, `z = (0, i)` the seven readings are:

  | Raw readout | Three singletons | Three pair sums | All three together | `I_3` |
  |---|---|---|---:|---:|
  | Squared-modulus total | `1, 1, 1` | `2, 2, 2` | 3 | 0 |
  | Competitor | `1, 1, 1` | `2, 2, 2` | 2 | -1 |

  The mixer sends `(q1, q2, q3)` to `(2 q3, -2 q2, 2 q1)`. The quarter-turn sends `(q1, q2, q3)` to `(-q2, q1, q3)`. Those two identities are why the largest absolute value is preserved up to the mixer's factor of two. The seventh reading, all three paths together, is where the totals `3` and `2` separate.
- Type: mechanized
- Holds on: terms: the two gates, without the all-triples law. The competitor is defined on the same Gaussian-integer lattice.
- Source: The seven readings and the gate permutation are computed in this project.
- Witness: Lean `seven_readings` states the table: the squared-modulus total of all three paths is `3` and its `I_3` is `0`; the competitor total is `2` and its `I_3` is `-1`. Lean `mixer_permutes_triple` and `quarter_permutes_triple` state the two permutation identities for every integer quadruple. Rust `third_order` on `born_total` and `competitor` returns `0` and `-1`. Rust `mix_triple` and `quarter_triple` match `gate_triple` after `mix` and `quarter_turn` on the coefficient window `-2` through `2`.

### FQ-MERMIN-OPS

- Statement: The nine Mermin–Peres operators, their commuting contexts, and the signs of their products are constructed in the upstream development `BornPresentationBridge.lean`. Rows multiply to `+I_4`. Columns 0 and 1 multiply to `+I_4`. Column 2 multiplies to `-I_4`. The grid is row 0 `I⊗Z`, `Z⊗I`, `Z⊗Z`; row 1 `X⊗I`, `I⊗X`, `X⊗X`; row 2 `X⊗Z`, `Z⊗X`, `Y⊗Y`. That construction turns a supplied parity target into an obstruction from a specified experiment. This project does not re-prove the operators. FQ-MERMIN uses the resulting sign vector as a supplied syndrome.
- Type: imported
- Holds on: terms: the upstream operator construction, cited and not copied. The local parity proof does not include those matrices.
- Source: `fm/lean/Math/WitnessedDifference/BornPresentationBridge.lean`, theorem `mermin_peres_operators_commute_and_multiply`, with `mpObs` documenting the grid.
- Witness: Lean `merminOperatorsImport` (a marker, not a theorem).

### FQ-CHANNEL-ISO

- Statement: The Kraus matrix `K = [[1, 1], [0, 0]]` has population column sums `1` and `1`. Its gram off-diagonal entry is `conj(K_00) K_01 + conj(K_10) K_11 = 1`, so `K†K` is not the identity. The population-shadow test refuses this matrix. The identity and the swap still resolve the identity and stay accepted. The fat Kraus `[[2, 0], [0, 0]]` stays refused.
- Type: mechanized
- Holds on: terms: a declared two-level Kraus family, read both by population column sums and by the gram `Σ A†A`.
- Source: `dag/derivations/09_finite_hilbert/tfq_0315_exact_density_ray_and_population_shadow.md`, status SOURCE_RECORD: the population shadow is separate from the operator that produced it. The numerical refusal is computed in this project.
- Witness: Lean `column_sums_do_not_resolve_identity`. Rust `kraus_resolution` reports column sums `1, 1` and gram off-diagonal `1`, and `channel_population_shadow` returns `NotAChannel`.

### FQ-POP-TABLE

- Statement: The Bell projector on the integer amplitude matrix `[[1, 0], [0, 1]]` and the separable mixture with equal mass on `00` and on `11` have the same population table `(1, 0, 0, 1)`. A determinant test has to say whether its input is a pure amplitude matrix or a table of probabilities. On a population table the test refuses. On the pure Bell amplitude the determinant is `1`. On the pure product amplitude `[[1, 1], [0, 0]]` the determinant is `0`.
- Type: mechanized
- Holds on: terms: an explicit role, pure amplitude or population table, on a declared `2×2` integer matrix.
- Source: `dag/derivations/09_finite_hilbert/tfq_0315_exact_density_ray_and_population_shadow.md`: the shadow of a pure projector and of a classical mixture can agree while coherences differ. The role refusal is computed in this project.
- Witness: Lean `population_table_is_not_an_amplitude_test`. Rust `bell_amplitude_population` equals `separable_half_mixture_population`, and `factors_on_declared_product` on `PopulationTable` returns `NotAnAmplitudeMatrix`.

## Dependency shape

The edges in the DAG follow the sources above. An edge labeled `does_not_derive` records a fence the source states. It is not a derivation of the fenced claim. FQ-INERT has no edges. In particular it has no edge to, or from, a node that would mark `<>` as Difference joined with Structure. FQ-WEIGHT-GAP does not derive FQ-L1. FQ-SELECTOR reaches FQ-L1 and FQ-BORN-VALUE only as a conditional route, and it does not derive FQ-BORN-UNIQ. FQ-MERMIN-OPS supplies the signs used by FQ-MERMIN. FQ-CPTP does not derive FQ-CHANNEL-ISO. FQ-ENT does not derive FQ-POP-TABLE.

## What the witnesses are

The Rust crate `code/rust/finite_qm` is a fresh implementation. Its tests call `born_l1_reencoding`, `two_path_interference`, `factors_on_declared_product`, `path_sum_step`, `kernel_action`, `channel_population_shadow`, `authority_from_structure`, `third_order`, `kraus_resolution`, and `bell_amplitude_population`. The binary `finite_qm_witness` keeps its original lines and appends the rival readings, the unresolved gram, and the population-table refusal. `factors_on_declared_product` takes a role. The pure-amplitude calls are the original factor and non-factor lines.

The Lean project `lean4` is a fresh project. Mechanized claims name the theorems in `claim_join.json`. Conditional, imported, scope-fence, Q-quarantine, and the derived representation claim are markers or a structure, not theorems. Continuum QED, continuum QCD, continuum quantum gravity, the continuum path integral, continuum unitary dynamics, and the interpretations are not registered as proved.
