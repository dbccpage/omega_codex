# Three projection results for the Chalmers paper

*Revised section skeleton with a worked two-mass calculation*

**Jeremy H. Carroll · Author’s working document**

## The argument in one question

If two histories give the same retained record, can an allowed next observation tell them apart? For a projection *q* and a readout *O*, an answer computed from *q* alone exists exactly when *O* is constant on each fiber of *q*. For a probabilistic readout, compare the entire outcome law. Once the comparison is stated this way, the three families need different proofs.

| Family | What the record keeps | What the lemma must establish |
|---|---|---|
| I. Many-body quantum states | A product of marginal states or a list of pair readings | An allowed joint observable or a time-dependent correlation distinguishes states with the same coarse record. |
| II. Diffeomorphisms and gauge | A physical history up to relabelling, followed by an apparatus record that omits the metric | All physical readings survive the first step. An explicit pair of geometries gives different readings after the second. |
| III. Relational time | Clock readings, locally accessible phases, and any route record actually received | The readout depends on which comparison the participants can make. In the triangle, one must also bound what any allowed measurement can achieve. |

**Placement.** Section 3 starts with the five-spin ring and adds the two-mass rate. Section 4 lets the metric vary at fixed, physically defined sites. Sections 4.1–4.3 carry that distinction into the pink-lamp experiment, the three-lab measurement and the single-reading promise. Section 5 then asks whether complete physical histories determine phenomenal presence.

**Provenance of the revision.** Fugu Max and Nemotron both supplied an attaining strategy and a matching bound. The manuscript uses the common sector argument and Nemotron’s explicit four-outcome measurement. The route construction below resolves the physical question left by their answers. The optimum of 5/8 is the success probability in the discrimination task.

## Family I. Many-body correlations

**Lemma I.1 · Pair agreement and product separation.** Use the five-cycle at its graph-state time. All ten pair marginals equal *I*₄/4, yet measuring any specified *Z X Z* triple gives the negative outcome with probability 1 in the evolved state and 1/2 in the product of its marginals. For the declared fifteen readings, the least possible maximum expectation error over product states is the root *r* ≈ 0.682328 of *r*³ + *r* = 1. Retain this comparison class when citing the number. A mixture of product states can itself have correlations. [Carroll, §7.8](https://github.com/dbccpage/omega_codex/blob/baa9189d723e55ff8b00efa06a7b5df61474644f/atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md#L3175)

**Lemma I.2 · The two-mass normal rate.** In the held-branch stage of a proposed quantum-gravity-induced entanglement of masses (QGEM) experiment, approximate each of two masses by two orthogonal, localized path states. Use the diagonal interaction with energies E<sub>ab</sub> = −Gm<sub>A</sub>m<sub>B</sub>/d<sub>ab</sub> and start in |++⟩, with |±⟩ = (|0⟩ ± |1⟩)/√2. The distances are fixed during the hold. Discard other forces and decoherence for this calculation. Let δ = E₀₀ − E₀₁ − E₁₀ + E₁₁. In the archive’s pure-state formula, insert the generator H/ℏ. Projecting (H/ℏ)|++⟩ orthogonally to |+⟩ at both sites leaves only its |−−⟩ component. Its coefficient is ⟨−−|H|++⟩/ℏ = δ/(4ℏ). Hence

**χ = [δ/(4ℏ)] |−−⟩, νₑ = 2‖χ‖ = |δ|/(2ℏ).**

The units are inverse time. Adding a term u<sub>a</sub> + v<sub>b</sub> to every E<sub>ab</sub> leaves δ unchanged. A concrete collinear geometry places A at 0 or *a* and B at *d* or *d* + *a*, with 0 < *a* < *d*. The distances in branch order 00, 01, 10, 11 are *d*, *d* + *a*, *d* − *a*, *d*. Substitution gives

**νₑ = Gm<sub>A</sub>m<sub>B</sub>a² / [ℏ d(d² − a²)].**

**Lemma I.3 · An independent check on the factor of two.** For this pure two-qubit state the branch amplitudes are exp(−iE<sub>ab</sub>t/ℏ)/2. Twice the modulus of their two-by-two determinant is the concurrence *C* = |sin(δt/(2ℏ))|. In Schmidt coordinates with probabilities *p*, 1 − *p*, put *u* = *p*(1 − *p*). The correlation residual has eigenvalues *u* ± √*u*, −*u*, −*u*. Its trace norm is *C* + *C*²/2, so its right derivative at zero is νₑ. For *a* = 1, *d* = 3 and *Gm*<sub>A</sub>*m*<sub>B</sub>/ℏ = 1 in consistent units, the rate is 1/24. The archive also gives *D*ₑ(*t*) ≥ νₑ*t* − 24*g*²*t*² for the incident norm bound *g* of the generator. If νₑ > 0, it certifies at least half the initial slope up to *t* = νₑ/(48*g*²). These are predictions for the matter branches. A claim about a gravitational mediator additionally needs a mediation model and exclusion of competing interactions. [Carroll, §5.3.1 and Theorem 5.1](https://github.com/dbccpage/omega_codex/blob/baa9189d723e55ff8b00efa06a7b5df61474644f/atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md#L504) · [Bose et al.](https://arxiv.org/abs/1707.06050)

## Family II. Geometry and gauge equivalence

**Lemma II.1 · Proper time descends to the orbit of the full experiment.** A history consists of a metric *g*, a timelike clock path γ, and two events on that path picked out by physical coincidences. Take signature (−,+,+,+). Its elapsed time is the integral of √[−g(γ̇,γ̇)]/c. Push the metric, path, and endpoints forward by the same diffeomorphism consistent with the specified boundary conditions. Pulling the integral back to the original path gives the same number. Thus this readout is well defined on the quotient. Holding a coordinate location fixed while moving only the metric would change the comparison. [S. M. Carroll, *Lecture Notes on General Relativity*](https://arxiv.org/abs/gr-qc/9712019)

**Lemma II.2 · Forgetting the metric loses a measurable relation.** Fix static spheres of areal radii *a* < *b* and a pulse train of fixed proper emission frequency at the inner sphere. Vary the Schwarzschild radius *s* in the exterior family 0 ≤ *s* < *a*. The observed frequency ratio is

**k = √[(1 − s/a)/(1 − s/b)].**

Fix a length *L* independently of *s*, then take *a* = 4*L*/3 and *b* = 16*L*/7. Both *s* = 0 and *s* = *L* are compatible with the retained radii and instructions. They give *k* = 1 and 2/3 respectively. Indeed a single ideal ratio identifies *s* within this one-parameter family, since *s* = (1 − *k*²)/(1/*a* − *k*²/*b*). The stronger inference to an arbitrary metric would require additional data. This example varies an exact exterior geometry while treating the clocks as probes.

**Lemma II.3 · A curvature check distinct from the graph calculation.** On a Minkowski background a pure linearized gauge perturbation has h<sub>μν</sub> = ∂<sub>μ</sub>ξ<sub>ν</sub> + ∂<sub>ν</sub>ξ<sub>μ</sub>. Substitution in the linearized Riemann tensor cancels the third derivatives of ξ in pairs. Thus a nonzero linearized curvature at a point excludes a pure-gauge perturbation on any neighbourhood of that point. On a curved background the variation of the curvature also contains the Lie derivative of the background curvature. An identification of a graph residual norm with a transverse-traceless radiation amplitude would need a map of spaces and gauge actions, boundary conditions and a norm estimate. [S. M. Carroll, §6](https://arxiv.org/abs/gr-qc/9712019)

**Scope of the literature bridge.** Torre’s theorem concerns observables formed by integrating local functions of vacuum gravitational Cauchy data and their derivatives in a closed universe. Its hypotheses differ from those of the finite two-observer example in §5. Relating them by a theorem would require an explicit map between their observables. A semiclassical extension of the product bound needs a regulated, gauge-compatible subsystem split, a specified classical comparison family and a finite incident interaction bound. Classical ensembles can have correlations across the split. A horizon entropy law would further require a link from a cut-restricted correlation rate to entropy. [Torre, *Gravitational Observables and Local Symmetries*](https://arxiv.org/abs/gr-qc/9306030)

## Family III. Relational time and the next measurement

**Lemma III.1 · Two elapsed times and one dial.** For two clocks sharing one excitation, φ = ω(τ<sub>A</sub> − τ<sub>B</sub>). With a shared readout reference, P(match | φ, θ) = [1 + cos(φ − θ)]/2. For equally likely φ = ±π/2, any fixed θ gives probability 1/2 on average. A partner’s route bit lets the receiver set θ = φ and attain 1. Proper time on each path, comparison of the clocks at reunion, and receipt of a classical route message are three specified operations. Page and Wootters instead formulate conditional dynamics relative to an internal clock in a stationary joint system. That construction is a separate possible extension. [Page and Wootters](https://doi.org/10.1103/PhysRevD.27.2885)

**Lemma III.2 · Only one joint number sector retains the sign.** Orient AB, BC, CA cyclically. A tail excitation contributes the edge phase. The eight equal-weight configurations give the following sufficient inventory under local number conservation.

| Local number sector | Configurations | Weight | Information about the promised sign |
|---|---|---:|---|
| (1,1,1) | 000 and 111 | 1/4 together | The coherent sum or difference is selected by the loop phase. |
| Six permutations of (0,1,2) | One each | 1/8 each | The conditional state is identical for both preparations. |

**Lemma III.3 · Achievability and optimality coincide.** Order each lab’s modes as incoming, outgoing. It measures the projectors onto |00⟩, |11⟩, (|10⟩ + |01⟩)/√2, and (|10⟩ − |01⟩)/√2. In (1,1,1), multiplying local signs distinguishes the two circulations’ relative sign perfectly. Guess in the other sectors. Dephasing both states by joint local numbers leaves a difference with only two nonzero eigenvalues, +1/4 and −1/4. Its trace norm gives the equal-prior upper bound 1/2 + (1/2)/4 = **5/8**, attained with one fixed measurement per lab and later comparison. Each individual lab’s reduced state is *I*₄/4. Direct enumeration of all eight excitation assignments and all 64 local record triples reproduced the two outcome laws and the optimum. Terms include two locally calibrated modes per lab, no shared phase reference, one copy, no route information and equally likely preparations. [Helstrom](https://www.sciencedirect.com/science/article/pii/S0019995867903026)

**Lemma III.4 · What a nonzero circulation rules out.** On the unfilled cycle, an edge-phase assignment is a difference of vertex phases exactly when Φ = ∑ₑφₑ ≡ 0 modulo 2π. If only C has different elapsed times on its two incident edges, Φ = ω(τ<sub>C</sub><sup>CA</sup> − τ<sub>C</sub><sup>BC</sup>). One out-and-back detour at √3 *c*/2 during *T* = 2π/ω supplies a relative lag of π/ω even in flat spacetime. With one elapsed time at every vertex, two zero edges force the last edge to be zero modulo 2π, allowing whole-period clock differences. Under that stricter promise H₀ is certain. Distinguishing which routes or forces produced a phase requires independent physical evidence.

**Return to Jeremy prime.** Diffeomorphism invariance has a proof about all the specified clock readings. The triangle has a witness for a relation erased by the three individual records. For Jeremy, the remaining lemma would have to identify something both the physical history and the appearance are required to preserve. Neither the loop phase nor the QGEM rate supplies that constitutive identification.
