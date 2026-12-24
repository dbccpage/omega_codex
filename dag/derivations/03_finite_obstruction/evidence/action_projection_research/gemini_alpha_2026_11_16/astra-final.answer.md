## 1. Final verdict

**Accept the finite mathematical core, with material corrections; reject the stronger claims of foundational selection, complete cohomological classification, and automatic clock–Bell coupling.** Gemini’s document is chiefly a reconstruction of Alpha and existing repository results—not evidence of new mathematical priority or a derivation of quantum mechanics from primitive comparison.

**DER-9161 is the sole authorized implementation.** Its supplied source matches the requested Bell-fragment result, and the validation record reports the required **502 fragment comparisons and 27 exact primal/dual LP baselines**. It remains an explicitly uncommitted slice, not an already merged theorem. No further coding is authorized by this assessment.

I have adjudicated the supplied text and source bodies only. I ran no build, check, search, or receipt authentication. Lean and Rust remain the checkable authorities for their literal statements; this verdict adds no theorem status or physical interpretation.

### Provenance and implementation links

The historical Omega revision `33531f7e…` must be distinguished from the supplied current base `00bf1c08…` and its uncommitted DER-9161 changes. Likewise, TFQM’s untracked 255-line working-tree file at local HEAD `e45ed2e…` is **not** the cited revision. The authoritative comparison here is the supplied [TFQM source at `5938a7b5790900f4282162386898efcaea62b5b3`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/5938a7b5790900f4282162386898efcaea62b5b3/lean4/CHSHNormAdmission.lean).

DER-9161’s exact supplied chain is:

- **DAG:** `DER-9161` / `BELL-FRAGMENT-BOUNDARY`; Lean imports DER-9160 and DER-9159.
- **Atlas research-map references:** `N08`, `RT-03`, through the [research map](dag/derivations/01_pregenesis/foundation_notes_research_map.md).
- [Derivation](dag/derivations/03_finite_obstruction/bell_fragment_boundary/README.md), [Lean source](fm/lean/Math/WitnessedDifference/BellFragmentBoundary.lean), [Lean receipt](dag/derivations/03_finite_obstruction/bell_fragment_boundary/evidence/lean.json).
- [Rust fragment comparisons](code/rust/checks/checks_g09/tests/test_bell_fragment_boundary.rs), [Rust exact LP baselines](code/rust/checks/checks_g03/tests/test_bell_fragment_boundary_lp.rs), [shared LP implementation](code/rust/checks/checks_g03/cf_negative_mass.rs).

The generated Atlas-page path and central DAG-file path are not supplied; I cannot authenticate those exact links.

The validation record reports five declarations using `propext` and `Quot.sound`, a 474-job Lake build, Rust workspace build, Fisher test **compilation**, active S1/S3/S4 gates, and 169 catalogue regressions. It expressly does **not** report a full Rust-workspace test run or legacy TFQM build. I make no fresh paper-audit count or cleanliness claim without its actual log.

## 2. Compact claim adjudication

“Candidate” below means potentially additional **repository coverage relative to inspected material**, not mathematical novelty.

| Source | Exact existing owner/anchors | Classification and necessary premises |
|---|---|---|
| L124, L135; G260–269 | No exact general graph theorem body supplied | **Sound after correcting G261.** Finite graph, rational vertex potentials, signed incidence and calibrated edge increments. |
| L128; G248–254 | No exact pointed-reflection owner identified in supplied sources | **Sound standard construction; candidate coverage.** Rational-linear maps, cone lineality, pointed target, and preservation of the cone—not merely its underlying quotient space. |
| L125–135; G275–288 | DER-9159, `WitnessedDifference.SignedBellReconstruction.report_section`, `isotropic_positive_iff`, `isotropic_minimum` | **Existing overlap.** Signed reconstruction and the isotropic positivity threshold are already covered, including optimized negative mass. |
| L105–111; G204–208 | DER-9161, `WitnessedDifference.BellFragmentBoundary.first_fragment_interval`, `second_fragment_interval`, `common_boundary_iff_positive_joint`, `separate_feasibility_loses_compatibility` | **Authorized implementation, not another candidate.** Supplied shared reconstruction interface, uniform singles, common scaling; normalized interpretation requires \(d>0\), \(0\le p\le d\). |
| L104; G171–187 | Reported Alpha `compose_assoc`, `singleton_probe`, `probe_complete`, `summary_must_separate`; related DER-52 `local_section_compatibility_necessary`, `three_window_frustrated_parity_obstruction` | **Sound, language-relative; substantial prior overlap.** Singleton probes and permitted contexts determine completeness. DER-52 is related work, not the generic contextual-equivalence theorem. |
| L88, L113 | TFQ-2621 `CHSHNormAdmission.l1_pr_witness`, `linfty_pr_witness` supply related controls; generic wiring theorem not identified | **Sound conditional closure/underdetermination.** Rational mixtures, declared independent resources or suitable joint law, acyclic local wiring, no communication/postselection. |
| L30–42 | DER-84, `OmegaCodex.Recovery.law_of_upper_half`, `reciprocity_of_law`, `bit_clause_scaled_of_law`, `chsh_sq_le_eight_scaled_of_law` | **Duplicate, with an erroneous “not derived inside” summary.** UpperHalf plus Doubling derives the law; reciprocity additionally needs nonnegativity; CHSH needs bounded probes and normalized stagings. |
| L33, L198 | DER-85 `OmegaCodex.Bridge.quadCapacity_conserves`, `gram_capacity_conserves`; DER-9203 `WitnessedDifference.ResolvedRepairCapacity.resolved_capacity_conserves` | **Existing constructions omitted.** They construct capacities after specifying quadratic readout; they do not select that readout uniquely. |
| L29, L46–50; G60–64 | TFQ-2621 `rac_quadratic_bound_of_parallelogram`, `informationCausality_of_parallelogram`, `chsh_sq_le_four_mul_sum_sq` | **Correct conditional algebra, but conflated hypotheses.** Orthogonal-column Bessel bounds are stronger than the generic RAC bit clause. G63 is correct. |
| L57–62; G100–125 | Reported Alpha `noisy_node_identity`, `decode_error_parity`, `boxes_count`, `c_three_quarters_certificate` | **Sound written operational argument; candidate probabilistic adapter.** Decoder identities alone do not prove independent-noise or entropy claims. |
| L62, L77; G127–131 | TFQ `InformationCausalityQuadratic` explicitly excludes Shannon-IC formalization | **Conditional isotropic selection, not general quantum characterization.** All-task sufficiency imports quantum realization, tensors, instruments, Born readout and entropy inequalities. |
| L157, L165 | DER-9160 `WitnessedDifference.NoisyTriangleMarginals.full_support_does_not_imply_positive_lift`; DER-9159 `isotropic_positive_iff` | **Correct distinction; overstated novelty/completeness.** Support compatibility does not imply positive probability extension. |
| L144; G303–307 | No supplied clock–Bell response theorem | **Overlap correct; uniform Bell rescaling unsupported.** A preparation, coupling, reduction rule and observables must be specified. |
| L176–181 | DER-9201 `WitnessedDifference.RelativePhasePairing.common_quarter_turn`, `relative_quarter_turn_iff_diagonal`; DER-173/195 phase-readout results | **Mostly existing nonselection controls.** Hermitian structure, phase operations and squared-modulus readouts are supplied, not generated by these results. |

A further literal scope point: DER-9161 proves **existence equivalence**, not a construction preserving every arbitrarily supplied boundary joint. Its integer numerator interfaces also should not silently be described as quantification over all real boundary values.

## 3. Strongest errors, surviving arguments, and corrections to Sol

### A. G261 is ill-typed; the cone result survives its repair

With \(t_\pm\in\mathbb Q^V\) and \(w\in\mathbb Q^E\), the correct equations are
\[
t=t_+-t_-,\qquad dt=d t_+-d t_-=w,
\]
not \(dt=t_+-t_-=w\).

Then \(A=[d,-d]\) indeed gives \(K=L=\operatorname{im}d\), and the positive cone in the quotient is zero. Feasibility becomes ordinary exactness.

The general pointed-reflection argument is also valid: \(K+L=K\), so
\[
[b]\in K/L\iff b\in K.
\]
A positive linear map to a pointed cone kills \(L\), hence factors uniquely.

But this **does not establish a complete cohomological invariant of contextuality**. For Bell marginals, \(L=0\): pointedization changes nothing, and the substantive problem remains membership in the positive marginal cone. The construction preserves an exact feasibility question; it neither solves its computational complexity nor supplies a universal physical explanation.

At \(c=3/5\), all context cells are \(2/5\) or \(1/10\), yet CHSH is \(12/5\). Thus support-only information misses a probability-magnitude obstruction. This does not refute the distribution-presheaf framework. “False positive” is ambiguous: vanishing is a false negative **for contextuality detection**.

Also, the cokernel **class of compatible Bell data** vanishes—not the entire cokernel. Rank nine in a sixteen-dimensional codomain leaves a seven-dimensional cokernel.

### B. The capacity audit omitted real derivations—but none removes the admissions

Recovery does not merely assume conservation:
\[
\texttt{UpperHalf}+\texttt{Doubling}
\xrightarrow{\texttt{law\_of\_upper\_half}}
\texttt{CapacityConservation}.
\]

The pinned TFQM source additionally contains
\[
\texttt{SO2TwoModeReversibility}
\Longrightarrow\texttt{UpperParallelogram}
\Longrightarrow\texttt{Parallelogram}
\Longrightarrow\texttt{InformationCausalityQuadratic}
\Longrightarrow S^2\le8.
\]

These are genuine conditional derivations. However, the SO(2) premise already measures the two modes through a **sum of squared norms**. Real scalars, the normed carrier, bounded linear effects and response prescription are earlier admissions. Therefore “parallelogram is the first unestablished premise” is not a route-independent conclusion.

Similarly, Bridge constructs quadratic and Gram models; DER-9203 constructs a capacity from resolved repair minima. Neither proves unique selection. No inspected inter-repository adapter literally transfers TFQM’s real norm structure into Recovery’s integer capacity interface.

The pinned conditional Born results must also be credited, notably `three_sector_norm_conservation_nonneg_normalized_implies_born`. Their conservation premise already identifies states through equality of sums of squares. “No derivation exists” is wrong; “no primitive-level selection follows from these conditional derivations” is accurate.

**Bessel versus RAC:** G60–G63 are correct under orthogonal unit axes. But
\[
E_{0y}^2+E_{1y}^2\le1
\]
is not the generic clause
\[
(E_{00}+E_{10})^2+(E_{01}-E_{11})^2\le4.
\]
The all-ones local table satisfies the latter and violates both column bounds. It is therefore a decisive counterexample to identifying them. The pinned TFQM source explicitly recognizes this distinction.

### C. Adaptive tree errors really are independent—but the proof needs more than “fresh boxes”

For one isotropic box,
\[
\Pr(\alpha=a,\varepsilon=e\mid x,y)
=\frac12\,\frac{1+(-1)^e c}{2}.
\]
Thus Alice’s output is uniform and independent of the input-independent error.

For independent copies, one may sample independent \(\alpha_v,\varepsilon_v\) at every node. Alice’s bottom-up labels depend on data and the \(\alpha_v\), **not** on the errors. Bob’s path depends only on independent \(K\). Conditional on any requested index, its distinct path errors consequently remain independent, with bias \(c\). This justifies
\[
G=D_K\oplus\bigoplus_j\varepsilon_j,\qquad
P_n=(1+c^n)/2.
\]

This is a sampler for actual protocol transcripts, not a local hidden-variable assignment to incompatible settings.

The independence assumption is indispensable: two equal correlated errors have individual bias \(c\), but their parity has bias \(1\), not \(c^2\). Likewise, separately non-signalling resource marginals do not ensure a jointly non-signalling resource.

The entropy series and rational bounds are sound:
\[
\frac{18}{25}(2c^2)^n\le I_n\le(2c^2)^n.
\]
At \(c=3/4,n=3\), \(P_3=91/128\) and \(I_3\ge6561/6400>1\), using eight bits, seven boxes and one message bit. The sufficient-depth rule is not an optimality theorem. The tighter decimal enclosure remains a reported certificate, not replayed evidence here.

Passing these trees is weaker than all-task IC. Quantum sufficiency requires the stated additional structure. The supplied primary-source follow-up establishes the Pompili–Weilenmann attribution and abstract-level counterexample claim, not inspection of its detailed proof or “ghostworld” construction.

### D. Clock overlap \(3/5\) does not rescale all Bell correlators

The recovered matrix satisfies \(U^TU=I\), and
\[
e_0^T(U^2)^TU^3e_0=e_0^TUe_0=3/5.
\]
That numerical claim is correct.

But tracing a clock from
\[
(|00\rangle|\tau_0\rangle+|11\rangle|\tau_1\rangle)/\sqrt2
\]
with real overlap \(\gamma\) gives
\[
E_{ZZ}=1,\qquad E_{XX}=\gamma,\qquad E_{YY}=-\gamma.
\]
Consequently, using Alpha’s \(Z/X\) measurement geometry can produce
\[
(c_0,c_0,\gamma c_0,-\gamma c_0),
\]
not uniform multiplication of the isotropic table by \(\gamma\).

A specified channel or suitable restricted observables can support uniform scaling. **The overlap alone cannot.**

### E. Sol’s historical limitations are superseded, not erased

The recovered annotations now permit algebraic review of G63 and the clock overlap. The initial Sol replies remain honest records of unreadable rasters, not evidence that those images were read. The 400 annotation nodes are not a demonstrated one-to-one map to 333 image IDs.

The supplemental review correctly retracts revision-based objections: the cited TFQM commit contains the proper RAC condition and explicitly disclaims Shannon-IC formalization. Its Pell warning also stands: the theorem’s linearity premise quantifies over **all real** \(a,b\); setting \(b=0\) already forces real linearity.

Finally, Gemini’s “Result 004” is a subsequent reconstruction, not an answer present in the supplied Alpha snapshot, where Prompt 004 remains ready to run. The Bridge digest at L27 is malformed; the supplied current digest is `845086c9417948e890d2eafa5f60cd3ac2131daeec5ec7fa229a9ac71b7d195f`.

## 4. Ranked next candidates—evaluation only, no coding authorization

These add identifiable coverage beyond DER-9161. Neither is established as absent repository-wide; focused string searches cannot establish semantic absence.

### 1. Independent-noise transcript-to-performance adapter

**Useful addition:** connect the reported deterministic decoder theorem to the probabilistic bias formula.

- **Prospective Lean scope:** finite rational product distributions; parity bias \(\prod_j c_j\); an explicit actual-transcript construction proving independence despite Alice’s adaptive inputs. Stop before real entropy.
- **Prospective Rust scope:** reuse Alpha fixtures, add heterogeneous-bias exact parity enumeration and independently summed shallow adaptive transcripts.
- **Falsification targets:** shared error coins, input-dependent noise, and reuse of a resource. These must invalidate the product conclusion rather than silently pass.

This is more useful than another isolated numerical \(3/4\) certificate.

### 2. Typed rational pointed-cone reflection adapter

**Useful addition:** formalize exactly what the shared clock/Bell interface preserves.

- **Prospective Lean scope:** lineality as a subspace, pointed quotient, lift-feasibility equivalence, and unique positive-linear factorization; reuse existing quotient/cone infrastructure where equivalent.
- **Prospective Rust scope:** exact witness/certificate controls for a subspace cone, a pointed cone and a mixed-lineality cone; reuse existing Bell data without reimplementing DER-9161.
- **Falsification targets:** dropping target pointedness, forgetting the quotient cone, or confusing signed solvability with positive feasibility.

This is standard mathematics packaged as a precise repository interface—not a new complete contextuality invariant.

## 5. What remains unresolved

- **Relative phase:** DER-173 and DER-195 already provide exact phase-component decoding and an order-six common relative-holonomy space. They also prove that minimum repair cost does not determine intensity, with the converse failing at order 24. DER-9201 constrains cross terms within a supplied Hermitian class. What remains open is selection of that class, its phase operations and readouts, and an operational map from clock increments or primitive comparisons to amplitudes and dynamics.

- **Primitive occurrence:** **OWE-05 remains open.** Conditional denotation when an occurrence is supplied does not justify supplying it. Endpoint separation, directed root selection and the semantic license for the occurrence are not discharged by a receipt or finite obstruction calculation.

- **Square-and-sum capacity:** DER-9203 genuinely constructs quadratic capacity by **squaring separately resolved minima and then summing**. DER-9202 rejects squaring their scalar total; DER-9203 further proves the stated total-factorization obstruction. These results explain consequences of the chosen readout, not why that readout is uniquely warranted. Sector resolution, prices, calibration and aggregation remain supplied.

**OWE-15 remains owed; IMG-03 remains IMAGINED; OWE-05 remains open. No physical law or universal ontology follows from the reported finite checks.**