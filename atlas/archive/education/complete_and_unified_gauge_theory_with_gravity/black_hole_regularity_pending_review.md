# Expansion, black holes and regularity: continued source review

This pass assesses PDF pages 186–195, continuing the expansion law from page 185 through Remark 45, which continues on page 196. All ten pages were rendered and inspected. Page 188 is a landscape table: formulas overlap column boundaries and the caption extends beyond the visible lower page boundary. Its extracted text is retained, but complete visible layout is not certified. Twenty localized transcription corrections are recorded separately; the raw transcription is unchanged.

These are provisional source assessments, not a finished paper-wide verdict. “Price” below means the additional definitions, assumptions, calculations or proofs needed for the stated conclusion. The new Lean module checks the narrower mathematical claims listed at the end. It does not construct a physical black-hole solution, cosmological fit, quantum gravity theory or complete evaporation process.

## 1. Oscillatory expansion and the claimed numerical predictions

**Source: 186:3–13, 30–58; 187:27–31; Table 12 on 188; 189:3–7.**

The continuation supplies
\[
 f(z)\simeq1+\epsilon\cos[\alpha\log(1+z)+\phi].
\]
It says the amplitude and phase follow from Chern–Simons invariants and knot signatures, but gives no evaluation map, selected invariant values, normalization or uncertainty propagation. The frequency \(\alpha\) also needs a definition. An oscillatory ansatz is not yet a derived function.

There is an immediate normalization condition. If \(H_0=H(0)\), \(H_0\ne0\), and the printed fractions satisfy \(\Omega_m+\Omega_{\rm top}=1\), then the proposed squared-Hubble law requires
\[
 \Omega_{\rm top}\epsilon\cos\phi=0.
\]
The printed fractions 0.31 and 0.69 do sum to one. With otherwise allowed choices \(\epsilon=0.1,\phi=0,H_0=1\), the right-hand side at zero redshift is 1.069 rather than 1. This does not refute every member of the family: a phase condition, a renormalized fraction or a redefinition of the prefactor can repair it. That choice must be stated and then used in the inference. Lean checks the equivalence and exact counterexample.

The logarithm requires the physical redshift domain \(z>-1\). Lean checks the derivative
\[
 f'(z)=-\epsilon\alpha\sin[\alpha\log(1+z)+\phi]/(1+z)
\]
away from the singular denominator, and positivity of \(f\) when \(|\epsilon|<1\). Neither result chooses the parameters or gives a late-time limit. For nonzero amplitude and frequency, the oscillation generally continues as \(z\to-1\); a constant asymptotic \(H\) therefore needs additional qualifications.

Table 11 correctly places 69.5 between the two quoted central estimates. That is weaker than Table 12's claim of agreement within error bars. The printed intervals are [68.5,70.5], [66.9,67.9] and [72,74]; the proposed interval overlaps neither observational interval. Lean checks those strict separations. If independent Gaussian errors were additionally assumed, the squared residuals in combined-variance units would be \(441/125\) and \(49/8\), respectively. These are conditional comparisons of printed numbers, not a data reanalysis or an automatic rejection of a cosmological model.

The historical rounded values can be traced to the Planck 2018 analysis and the SH0ES result \(73.04\pm1.04\). Their inference procedures and model dependence matter. Different values of \(H(z)\) at different redshifts are already expected in an expanding cosmology; explaining the Hubble tension requires predicting the discrepant estimators of the same present-day parameter from their respective data pipelines. Merely inserting redshift dependence does not do that. [Planck 2018 VI](https://arxiv.org/abs/1807.06209), [Riess et al.](https://arxiv.org/abs/2112.04510)

The density-fraction comparisons use rounded values without a dataset, covariance, model or fit specification. The asserted theoretical uncertainty \(69.5\pm1.0\) likewise needs an origin. A dimensional Hubble rate cannot follow from a bare dimensionless topological integer without a physical scale and conversion rule.

The table's \(a(t)\sim t^{2/3}\) is a matter-dominated limiting behavior, not a general early-universe law covering radiation and inflation. The displayed Hubble formula omits radiation and curvature terms; its regime must be bounded. Table 12 also compares overlapping model ingredients as if they were wholly separate theories. Scalar-field inflation need not be a complete late-time cosmology, and a phenomenological fit parameter is not, by itself, a demonstrated fine-tuning problem.

**Price:** derive and normalize \(f\), identify every dimensional scale, specify the background and observational clocks, provide the data likelihood and covariance, and reproduce the stated central values and uncertainties without using them as hidden calibration inputs. Derive each claimed limiting regime. Separate model assumptions from criticism of competing models.

## 2. Eternal cycles and Machian inertia

**Source: 186:14–29; 187:3–26; 188:77–91.**

The text predicts indefinite cyclic modulation without heat death, recollapse or vacuum decay. The supplied oscillatory redshift function does not establish geodesic completeness, thermodynamic behavior, vacuum stability or an infinite sequence of physically admissible transitions. The stated “exhalation” is slower expansion rather than necessarily contraction. Those meanings must not be interchanged.

A smooth transition at one epoch does not prove absence of a beginning; an oscillatory coefficient does not prove absence of a terminal instability. The entropy, energy exchange, expansion and stability equations are missing. An eternally existing solution, if constructed, would still need a specified class of initial conditions and a stability theorem.

The Mach discussion contains historical attribution, a reported private conversation, and a proposed mechanism. They are different evidence types. Reference 223 identifies Einstein's 1918 paper; the primary scan was located but its historical argument was not independently checked in this pass. Reference 224 is a private communication, which this review cannot independently verify. These attributions do not supply the mathematical mechanism.

The proposed mechanism replaces freely chosen boundary conditions with holomorphic global consistency and then says local inertia is uniquely determined. Holomorphicity does not select a unique field or numerical inertia without equations, boundary or regularity data, and a uniqueness result. Constant holomorphic families already illustrate the remaining freedom. The text itself invokes holomorphic boundary data while announcing the removal of the boundary-condition problem. Global topology and temporal extension must be connected to an actual inertial response tensor or coefficient.

**Price:** state a gauge-invariant coherence variable, evolution and stability conditions, a physical time and completeness criterion, and thermodynamic assumptions. For the Mach claim, define inertia operationally, give the map from matter distribution to local response, and prove existence and uniqueness with all boundary data exposed. Historical motivation remains motivation.

## 3. Black-hole metrics and the regularity claim

**Source: 189:8–40; 190:3–42.**

The Schwarzschild and Kerr formulas are recognizable imported GR metrics with \(c=1\). Their parameter ranges, coordinate domains and physical interpretation should be explicit. A Kerr horizon requires the appropriate subextremal or extremal parameter condition; arbitrary \(a,M\) do not describe the same causal structure. The Schwarzschild horizon at \(r=2GM\) is not the \(r=0\) curvature singularity. A proposed replacement of one does not automatically replace the other.

The paper supplies no replacement metric, connection or solution of the previously asserted field equations. It instead identifies singularities with torsional defects, forbids isolated defects by global consistency, and identifies the core with an \(S^3\) cycle or knot excitation. A cohomology extension condition is not a curvature estimate. A Hopf invariant classifies an appropriate map; it does not alone determine frame dragging, an ergosphere, an event horizon or stability of an excitation.

There is a valid bounded statement available: a continuous scalar invariant of a specified smooth, nondegenerate metric on a compact domain is bounded. The paper has not supplied that metric or shown that its physical projection and evolution preserve those hypotheses. Compact topology alone does not control a family of changing metrics, approaching degeneracy or developing large derivatives. Quantized integral data also do not give pointwise curvature bounds without analytic estimates.

The displayed limit of the Kretschmann scalar presupposes a physical metric, a radial variable and a defined approach to the core. None follows simply from compactness of the internal \(S^9\). Geodesic completeness is a further statement about solutions of a geodesic equation. Bounded curvature, topological compactness and global sections are not interchangeable certificates of it, especially after a Lorentzian projection. Table 13's claims about infallers, extendable geodesics and preserved causal boundaries therefore remain unproved.

Calling every singularity a cohomological obstruction is too broad. A field can become unbounded while the underlying bundle topology remains unchanged; conversely, nontrivial topology does not necessarily produce a singular field. The global bundle must be distinguished from a particular field solution.

**Price:** construct the replacement geometry and its exterior matching; prove the field equations, curvature bounds, causal/horizon properties, geodesic extension and stability. State whether estimates concern one fixed solution or all admissible solutions. No regularity conclusion should be transferred from an internal compact domain without the projection theorem.

## 4. The state count and the area law are incompatible as stated

**Source: 190:43–52; 191:3–17.**

An infinite mode set is not by itself a proof of information loss. A finite Hilbert space is not by itself a proof of unitary evolution. Compact elliptic spectral problems generally have an infinite sequence of eigenvalues, with finite multiplicity at each eigenvalue. A finite conformal-block sector needs a separate topological theory, level, boundary and constraint construction. Corollary 11 and Theorem 34 were already assessed in the holonomy ledger; their citation here does not fill those gaps.

The TQFT assignments are also mixed. In conventional SU(2) Chern–Simons theory, \(k+1\) counts integrable labels and is the unpunctured torus Hilbert dimension. An unpunctured two-sphere has a one-dimensional state assignment. A closed three-manifold receives a partition amplitude; it is not generally assigned that torus Hilbert space. The trace identity is \(Z(X\times S^1)=\dim\mathcal H(X)\), not \(Z(M)=\dim\mathcal H(M)\) for every closed three-manifold. In particular \(Z(S^3)=S_{00}\), with framing conventions, rather than generically \(k+1\). These distinctions are explicit in Witten's sections 4.4–4.5, equations 4.30–4.39. [Witten](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/witten.pdf)

Independently of that assignment problem, accept the printed count \(d=k+1\) and area \(A=4G(k+\gamma)\) provisionally. For any normalized probability spectrum,
\[
 S=-\sum_{i=1}^{d}p_i\log p_i\le\log d.
\]
Lean proves this for arbitrary nonnegative real probabilities, including zero entries, and connects it to the repository's existing entropy definition. It uses Mathlib's actual logarithm, not a fitted numeric approximation. The application to a density operator uses its normalized nonnegative eigenvalues; no entropy postulate is derived from the Hopf data.

For fixed \(\gamma\), the printed area is linear in \(k\), whereas the maximal entropy of \(k+1\) states is logarithmic. The claimed
\[
 S_{\rm BH}=k+\gamma-\tfrac12\log(k+\gamma)+O(1)
\]
cannot be the entropy of those same \(k+1\) states for all large \(k\). A bounded remainder cannot close a linear deficit. Lean checks the area substitution, the logarithmic count divided by the area-scale variable tending to zero, and the displayed leading area expression divided by its argument tending to one. The final bounded-remainder comparison is a written consequence of those limits, not a separately packaged Lean theorem.

One can repair a state count by introducing the additional punctures, multiplicities or physical degrees of freedom that make the count grow exponentially in area. But then equation 202 must change, and the new degrees of freedom and their measure must be derived. Alternatively the purported entropy must be identified as a different quantity; it then cannot simply be called the quantum entropy of the stated Hilbert space.

The claimed universal \(-\tfrac12\log A\) agreement with reference 231 is inaccurate. Sen tracks the field content, dimension, zero modes and ensemble. His four-dimensional pure-gravity rotational-singlet example has coefficient \((212/45-3)\log a\); with \(A\propto a^2\), that is \(77/90\log A\) up to a constant, not \(-\tfrac12\log A\). This is a specific counterexample to universality, not a claim that every Sen ensemble has the same coefficient. [Sen, section 1 and equation 4.5](https://arxiv.org/pdf/1205.0971)

**Price:** identify the manifold and boundary to which each state assignment belongs; compute the actual physical Hilbert dimension; define the ensemble and entropy; derive a state count consistent with the area asymptotic; and compare the same ensemble and field content with the cited logarithmic correction.

## 5. The proposed Page function is a bound-shaped ansatz, not an evaporation proof

**Source: 191:18–53; 192:3–12.**

For the displayed function, the arithmetic is sound on \(0\le m\le K=k_{\rm init}\): both endpoints are zero, and reflection \(m\mapsto K-m\) leaves it unchanged. Lean checks these facts. For odd \(K=2n+1\), the two adjacent integer steps \(n,n+1\) have equal central values. “The Page time \(K/2\)” needs this discrete qualification and a conversion from emission step to physical time.

The dimension bound
\[
 S_{\rm rad}\le\log\min(d_{\rm BH},d_{\rm rad})
\]
becomes equality only for an appropriate maximal-entanglement condition. No state, amplitudes or evolution enforcing that condition is supplied. A normalized pure product projector on two two-level factors has a pure marginal and zero entropy, while the displayed formula at \(K=2,m=1\) gives \(\log2>0\). Lean reuses the existing integer tensor/partial-trace code to verify the projector, trace and marginal, then reuses the existing spectrum entropy to check the mismatch. This refutes inference from dimensions alone; it does not assert that the product state satisfies unspecified additional fusion constraints.

Page's random-state calculation is an average with finite-size corrections, not equality with the logarithm of the smaller dimension for every pure state. His 2013 evaporation calculation explicitly assumes unitary evaporation and fast scrambling and gives an approximation for a stated emission model. It does not derive the manuscript's exact mirror curve or prove unitarity from an endpoint. [Page 1993](https://arxiv.org/abs/gr-qc/9305007), [Page 2013](https://arxiv.org/abs/1301.4995)

There is also a dimension-accounting obligation. At an intermediate step,
\[
 (K-m+1)(m+1)=K+1+m(K-m)>K+1
\]
for \(0<m<K\), as Lean checks. Therefore the two displayed factor counts cannot be an unrestricted tensor factorization of a fixed \(K+1\)-dimensional total system. The proposed direct sum of fusion sectors could change the accounting, but its sector dimensions, constraints and state weights must be supplied and the entropy recomputed. The present formula does not perform that computation.

Pure output is weaker than reversible evolution. Lean checks an exact erasure map with two Kraus matrices whose completeness identity holds: the two distinct basis projectors both map to the same pure projector. The map is not injective. The standard complex quantum-channel interpretation of these integer matrix identities is an explicit import; no new generic partial-trace or channel library was duplicated. This demonstrates why endpoint purity alone cannot establish a unitary evaporation map.

Fusion associativity constrains multiplication coefficients. It does not by itself supply a Hilbert inner product, unitary associators or a dynamical map preserving all input inner products. Even preservation of purity for selected inputs is insufficient. The modular S-matrix acts on a specified label domain; identifying it with an information-transfer process requires a complete state map.

The floor-law \(k(t)=K-\lfloor\alpha t\rfloor\) needs a nonnegative-level domain and stopping rule. Different levels ordinarily label different theories; a transition between them requires more than a list of dimensions. A level in \(H^3(S^3;\mathbb Z)\), a Hopf class in \(\pi_3(S^2)\), and a first Chern class in degree two are distinct data. In particular a nonzero \(c_1\) cannot be a degree-two class on \(S^3\) itself; a suitable base must be named. Kato–Rellich controls specified operator perturbations under analytic hypotheses, not arbitrary changes of topological level or a complete evaporation channel.

Noncompactness alone does not eliminate Chern–Simons level restrictions; boundary conditions and allowed large gauge transformations matter. Nor does a globally pure final state preclude approximately thermal reduced observations. “Topologically ordered” requires a state or phase criterion.

Reference 234 is an identified companion manuscript, not a derivation contained in these pages. A title listing was found, but the attempted PhilPapers and PhilArchive pages returned access errors; its contents were not audited. Conclusions depending on it remain unverified here.

**Price:** give the level-transition dynamics, full constrained Hilbert assignments, initial state, normalized amplitudes and emission channel. Prove isometry or unitarity for all relevant inputs, calculate the reduced state and its entropy, and account for sector/charge information. Preserve the correct elementary curve identities as conditional arithmetic.

## 6. Theorem 74: odd dimension does not establish exact ultraviolet finiteness

**Source: 192:13–29.**

The critical heat coefficient vanishes in the familiar smooth closed Riemannian Laplace-type setting in odd dimension. That is a conditional analytic theorem, not a consequence of an operator merely being called Beltrami or a shell being compact. The operator order, ellipticity, domain, boundary, gauge fixing, ghosts, determinant phase and zero modes must be specified.

More directly, the paper prints \(\zeta_P(0)=-\dim\ker P\) and immediately concludes scale independence. For the nonzero-mode zeta function and a positive rescaling parameter,
\[
 \zeta_{P/\mu^2}(s)=\mu^{2s}\zeta_P(s),\qquad
 \log\det{}'(P/\mu^2)=\log\det{}'P-2\zeta_P(0)\log\mu.
\]
Thus its own stated value gives a \(+2\dim\ker P\log\mu\) term. Lean checks the actual derivative of the rescaled differentiable function, the shift, its nonvanishing at \(\mu=2\) when the supplied kernel dimension is nonzero, and the zero-kernel special case. The geometric zeta function and heat-kernel hypotheses remain imports. Vassilevich's equations 2.32–2.33 retain the scale term and explicitly require separate treatment of zero and negative modes; section 4.1 states the closed Laplace-type assumptions for odd heat-coefficient vanishing. [Vassilevich](https://arxiv.org/pdf/hep-th/0306138)

A primed determinant omits zero eigenvalues but does not integrate the corresponding coordinates. An unconstrained real Gaussian zero mode has integrand one and infinite Lebesgue mass. Lean checks this actual extended-valued integral. Gauge-volume cancellation, compact zero-mode domains or collective-coordinate measures could change the answer, but must be specified rather than inferred from the prime.

The assertion that every action sector is exactly Gaussian is not established by the spectral decomposition. A quadratic norm in curvature is generally nonlinear in a nonabelian connection; interactions and background dependence were already identified in the action/holonomy reviews. A Gaussian fluctuation approximation does not remove higher interactions from the full action. Zeta regularization of one determinant also does not prove convergence of all unregularized sums or all perturbative orders.

The hierarchy includes \(n=5\), hence \(S^{11}\), while earlier physical-shell selections emphasize \(S^9\). This is not automatically inconsistent, but the physical versus auxiliary status must be stated. Finiteness on each selected finite shell supplies no uniform bound or justified limit for the universal infinite hierarchy.

**Price:** state the exact operator class and measure, separate nonzero and zero modes, retain or cancel the scale dependence with a demonstrated normalization, and prove the interaction/loop and shell-limit assertions. A restricted determinant statement can be salvaged; the printed global conclusion cannot be inherited from it.

## 7. The renewed dark-sector derivation still needs the physical reduction

**Source: 192:30–44; 193:3–51; 194:3–39; 195:3–52.**

The summaries claim no additional fields or parameters, a complete particle-spectrum derivation, flat and quantized rotation velocities, Tully–Fisher scaling, no dark matter particles, exact \(w=-1\), and mode-coherent lensing/growth signatures. Each is a separate assertion. Existing mass, determinant and unit-conversion gaps remain; repeating the derivation chain does not close them.

Flux quantization is an integral constraint. It does not alone force the pointwise profile \(|\Omega(r)|=n/r\) or a \(1/r^2\) density. A field equation, geometry, symmetry, boundary conditions and relation between \(F\) and \(\Omega\) are needed. Even a discrete operator spectrum generally permits continuous superposition coefficients, explicitly real \(c_n\) in equation 211. Quantized eigenvalues therefore do not alone prove a discrete distribution of galaxy velocities.

The nonexistence of a dark matter particle is stronger than showing that one model does not require such a particle. Excluding an additional species needs an exhaustiveness argument, not a geometric substitute for selected observations. A shared mode label likewise does not calculate a cross-correlation, a lens time delay or a growth index. Absence of an extra fluid does not by itself imply that modified gravity changes growth only kinematically.

Equation 206 is a Chern-period evaluation on \(\mathbb{CP}^1\). It must be distinguished from a real connection integral and its exponentiated holonomy. The nontrivial two-cycle is not a noncontractible loop in the simply connected base \(\mathbb{CP}^4\); curvature can produce holonomy around contractible loops. A horizontal curvature two-form does not restrict to a nonzero two-form on a one-dimensional fiber. Fiber integration, tensor contraction, dimensional reduction and conversion to a spacetime stress tensor therefore require explicit operations.

Theorem 75 has a valid conditional core: if the physical stress tensor is a vacuum term with \(p=-\rho\) and \(\rho\ne0\), then \(w=-1\). Lean checks that ratio and the need to exclude zero density. The coefficient's magnitude, positivity, constancy and derivation from the bundle remain separate. Equation 207 writes the cosmological term on the right with a plus sign, while the later effective-stress definition uses a minus sign; the chosen Einstein-equation normalization and side of the equation must be reconciled. The ratio alone does not settle that sign convention.

A metric-independent integral action has zero metric variation, whereas a constant times the spacetime volume gives a metric-proportional stress. The paper must derive the latter rather than infer it merely from the former's integer value. It also must account for other fields' vacuum contributions; assigning a topological term does not prove that their effective contributions vanish. Theorem 79 is cited for the missing averaging step. Its pp.197–198 continuation has now been assessed in regularization_anomaly_pending_review.md; the action, determinant and physical vacuum-map gaps remain unresolved.

Theorem 76 repeats earlier errors rather than repairing them. Constant nonzero \(H\) gives exponential expansion and \(q=-1\), not zero. Its Raychaudhuri reduction still needs the missing constraint. The distance integral's first-order correction is a path average, not generically the endpoint \(\epsilon(z)\). With \(D=d_L/(1+z)\), \(H_{\rm inf}=1/D'\), and the displayed constant-background integral, \(H_{\rm inf}=H_0N\) and
\[
 q_{\rm inf}=-1+(1+z)N'/N.
\]
The sign is positive under that convention. These results are already checked in GaugeDarkSectorObstructions and are reused, not reimplemented.

The open-path phase ratio also needs endpoint gauge conventions and a derivation connecting wave phase to travel time, redshift, beam area and luminosity distance. Calling it indistinguishable from a refractive medium does not supply those observables. The four advertised discriminants remain qualitative until propagation and perturbation equations are solved.

Remark 45 attributes the Newtonian correction to a general Einstein–Cartan reduction and treats cylindrical symmetry as an application condition. That distinction is reasonable as a proposed structure. The pp.196–205 continuation now examines Theorems 77–79 and completes the remark; the source, radial-geometry, determinant and additional-parameter gaps are recorded in regularization_anomaly_pending_review.md.

**Price:** read and test the continuation, derive the projection and stress tensor, state all coupling and mode-amplitude inputs, and calculate observables. Preserve the valid conditional equation-of-state algebra while keeping it distinct from a derivation of dark energy.

## Evidence and remaining work

The new Lean module checks 33 declarations: oscillation normalization, derivative and positivity; exact printed-table arithmetic; the finite real-probability entropy bound and existing entropy interface; area substitution and asymptotic ratios; the proposed curve's endpoints, symmetry and odd-level central values; tensor-dimension accounting; reused partial-trace/product-state witnesses; erasure noninjectivity and Kraus completeness identities; actual zeta-rescaling derivatives; the divergent zero-mode integral; and the conditional vacuum ratio. Its source and transitive local imports are bound in the receipt. No admitted proof or new Rust implementation is introduced.

Existing Rust code already supplies the graph validator, exact partial-trace machinery and a separate declared simplicial Page schedule. That schedule is not a state-derived entropy proof and is not substituted for this manuscript's different formula. The new graph mapping uses the existing validator; its replay and refusal controls are bound in black_hole_regularity_mapping_repository_check_receipt.json.

The primary-source checks were targeted, not full audits: Witten's assignment/trace formulas, Sen's stated ensemble example, Page's abstracts and assumptions, Vassilevich's operator/scale conditions, and SH0ES's reported baseline. The companion paper and historical private communication remain unchecked. Table 12's clipped caption and overlapping formula layout remain explicitly limited.

Mapping follow-up: 146 provisional assessments now assign all 491 substantive fragments on pp.186–195, with 19 layout fragments classified separately. The mixed header/table fragment on p.188 remains substantive. The ledger separates 12 explicit named references from 194 inferred support links, links all 33 new declarations and the reused dark-sector checks with their limits, and updates three earlier continuation assessments. Four existing named headings were assessed in this mapping pass. Remark 45 and Theorems 77–79 are now read and mapped by the pp.196–205 continuation; seven earlier pending assessments have been updated with preserved prior verdicts. Structural replay is recorded separately. Continue from p.206, then complete the earlier coverage gaps, exact numerical replays, full formalization and final readable source-faithful edition. The full goal remains active.

