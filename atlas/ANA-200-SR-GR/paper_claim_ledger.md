# Claim ledger for *What a Repair Must Preserve*

**Companion manuscript:** [paper.md](paper.md)  
**Edition:** Standalone working edition, 10 December 2026  
**Author of the consolidated research draft:** Jeremy H. Carroll

**Layout on 31 December 2026:** all Rust is one crate, [`code/rust`](code/rust/README.md); the Python package `gr_l1` is [`code/python`](code/python); Lean is [`lean4`](lean4); the machine-readable map from claim to files is [`dag/derivations.json`](dag/derivations.json). Source files of the original consolidation that are no longer in the tree link to git history. The runner `scripts/verify_monograph.py` and the reviewer notebook named below are no longer in the tree, so §6.3 cannot be replayed as written.

## 1. Purpose and evidence rules

This is the active claim ledger for the consolidated monograph. It records the exact terms of the manuscript's 29 numbered claims, the disposition of the earlier claims, and the checks actually performed for this edition. The original consolidation used 18 supplied files. Section 7 retains their hashes and identifies the additions to the standalone edition.

The current corrected manuscripts and ledgers take precedence over older reviews of earlier versions. A historical finding that has already been corrected is not relabeled as a present defect. Conversely, a later document's statement that a module or theorem exists is not an execution of that artifact.

### Status vocabulary

| Status | Meaning in this edition |
|---|---|
| **DEFINED** | Terms or conventions explicitly supplied by this paper. Their physical selection is not claimed. |
| **PROVED** | A mathematical proof is supplied in `paper.md`, using its stated assumptions and any named standard imported theorem. This is not a claim of Lean verification or research priority. |
| **IMPORTED** | A standard external theorem is used within the cited source's scope. |
| **CHECKED** | The finite instance was independently reconstructed and executed for this edition. Exact and floating checks are distinguished. |
| **REPORTED** | An attached document describes an earlier computation, test, or formal proof; the underlying artifact was not supplied and rerun here. |
| **OPEN** | A specific bridge or construction is still needed. The missing object is identified. |
| **REQUIRES_CORRECTION** | Source master row kept verbatim at its own status (PO-035 R01–R04, §10); release-blocking obligations are open and finite mechanisms beside it do not promote it. |
| **RETIRED AS STATED** | The old inference is false, underspecified, circular, or unsupported by its stated construction. This does not prohibit a different future model with additional premises. |

These labels apply to a claim together with its hypotheses. A finite theorem can be proved while a physical interpretation of it remains open. An exact computation can check a supplied example while leaving a universal theorem unproved. A source hash identifies the bytes reviewed; it does not certify the mathematics in those bytes.

## 2. Active manuscript claims

Source IDs `S01`–`S18` refer to §7. External references `R1`–`R10` are listed in the manuscript. `V01`–`V11` identify the exact check groups in §6; `N01` is explicitly floating point.

### 2.1 Repairs, closure, and growth

| ID | Claim and required terms | Status and evidence | Provenance / boundary |
|---|---|---|---|
| **P01** | Finite real spaces, a linear repair map, strictly positive coordinate weights, and a datum define a weighted absolute residual problem. | **DEFINED.** Paper §1. | S01, S02, S04, S07. The carrier, weights, and notion of admissible repair are supplied. No claim that counting alone forces \(\ell^1\). |
| **P02** | Distance to \(\operatorname{im}D\) is attained and defines a quotient norm; zero iff image membership; translation invariance, absolute homogeneity, triangle inequality, and a Lipschitz estimate. | **PROVED.** Finite-dimensional closed-subspace argument, paper §2.1. | S01/S02, `GR-THM-4.1`, `GR-DEF-4.2`, `GR-THM-8.6`. Real quotient completeness does not imply completeness of a rational vector space in the same metric. Zero weights are excluded. |
| **P03** | Exact weighted duality: \(\Phi=\max_{D^Tw=0,\,\lvert w_i\rvert\le a_i}w^T\omega\). Feasible primal and dual data with equal objective certify optimality; rational data admit rational optimal certificates. | **PROVED**, using standard finite LP duality [R1]. **CHECKED** on V01's 375 instances. | S01/S02, `GR-THM-5.1`, `5.2`, `8.4`. Annihilator in general; circulation only with the requisite incidence interpretation. Elimination alone is not a general LP algorithm. |
| **P04** | On the cyclic triangle, \(\Phi=a_{\min}\lvert\sum_i\omega_i\rvert\). Equal spreading is optimal for equal weights, generally not for unequal weights. | **PROVED** by a lower bound and saturating certificate. **CHECKED**, V01. | S01, S02 `GR-INT-M4.3b`, S08. The weighted formula corrects an ambiguity in the earlier symmetric fit. No claim about an uninspected implementation. |
| **P05** | For \(ED=0\), \(0\to\ker E/\operatorname{im}D\to V/\operatorname{im}D\to\operatorname{im}E\to0\). | **PROVED**, paper §3.1. | Compact synthesis of S01, S04, S08. This is a new derivation in this edition, using standard quotient algebra. Nonclosure is not itself a cohomology class; no canonical norm splitting follows. |
| **P06** | Faithful cell inclusion with the same old positive weights gives \(\Phi_K(i^*\omega')\le\Phi_{K'}(\omega')\). Adding only successor cells leaves the old predecessor repair quotient unchanged. | **PROVED** by restriction, paper §3.2. | S04/S05, S08, `GR-INT-M4.5`. Requires full cellular repair spaces or the stated compatible restriction property; it is not an assertion about arbitrary separately imposed boundary-repair constraints. |
| **P07** | Filling a triangle changes \(H^1:\mathbb R\to0\), exposes \(E\omega=1\), preserves \(\Phi(1,0,0)=1\), and changes the counting-inner-product Laplacian spectrum from \(\{0,3,3\}\) to \(\{3,3,3\}\). | **PROVED**, **CHECKED**, V01–V02. | S01, S03 `HELL-C5A`, S04, S08. Finite gap is retained; physical mass/inertia is not inferred. |
| **P08** | A class extends as a closed class iff its relative connecting class is zero. The filled-triangle connecting map is an isomorphism. | **PROVED** via the short exact sequence of cellular cochains, paper §3.3. | S08 and standard relative cohomology. Absolute exactness and relative nontriviality are compatible. |
| **P09** | Bounded finite filtrations converge to associated-graded cohomology; integral extension data may remain. The displayed cokernels are \(\mathbb Z/4\) and \((\mathbb Z/2)^2\). | **IMPORTED** convergence [R2]; **PROVED/CHECKED** elementary cokernel example, V10. | S08. No guarantee for arbitrary future growth. A general nonclosed cochain is not automatically an object with the asserted nonzero derived-category class. |

### 2.2 Transport and witnesses

| ID | Claim and required terms | Status and evidence | Provenance / boundary |
|---|---|---|---|
| **P10** | Repair-compatible contractions decrease quotient cost. Reflection of zero holds exactly when \(F^{-1}(\operatorname{im}D')=\operatorname{im}D\). A contractive repair-compatible retraction gives equality. | **PROVED**, paper §4.1; elementary controls **CHECKED**, V03. | S07/S08 plus strengthened criterion in this edition. Raw injectivity alone is insufficient. Successor injectivity preserves nonclosure only with its commuting square. |
| **P11** | Residual-cost loss is nonnegative and telescopes under composition. | **PROVED**, paper §4.2; **CHECKED**, V03. | S07. This cost can change through reweighting or a changed repair image without loss of raw information; no entropy interpretation is automatic. |
| **P12** | Signals encoded inside the repair image are erased by the quotient. A direct-sum block with zero repair component retains an independent signal and yields \(\Phi_D(p)+\lVert H\rVert\). | **PROVED**, paper §4.3. | S01/S02 `GR-THM-8.3`. Corrects an encoding blind spot, not the ADM/Wheeler–DeWitt constraint algebra. Block units must be normalized. |
| **P13** | An observable factors through a report iff it is constant on report fibres. A preceding bijection does not turn a noninjective report into an injective one. | **PROVED**, paper §4.4. | S06, S12, `GR-INT-M4.2`, `DER-12800/12802`. Finite/report-theoretic conclusion; no astrophysical irreversibility theorem. |
| **P14** | A deterministic exact readout alternating sign after each repeatable loop needs two states and has a two-state realization; constant return needs one. | **PROVED** for fixed initial output and state-determined output, paper §4.4. | S06 and the finite history discussion in S04. Does not determine particle statistics or the cost of a many-body computation. |
| **P15** | For the five-triangle fan, a private-edge residual increases under every positive coexact quadratic-gradient step. The common-edge fixture changes \(5\to20/3\) at step \(1/3\). | **PROVED**, paper §5.1; **CHECKED** exact Gram/formula and four positive step controls, V04. The universal quantifier comes from the proof. | S01/S02 `GR-THM-8.7`; all-step failure is strengthened here. Damping at \(1/7\) fixes the common-edge fixture only. |
| **P16** | A dual linearization witness with \(\lVert J^Ty\rVert_\infty\le\eta\) and a validated remainder budget excludes roots locally when \(y^TF_0-\eta\rho-M\rho^2/2>0\). | **PROVED**, paper §5.2. | S06's nonlinear-certificate program. Actual geometric derivative bounds and branch admissibility are required inputs, still OPEN in the general Regge application. |

### 2.3 Geometry and limits

| ID | Claim and required terms | Status and evidence | Provenance / boundary |
|---|---|---|---|
| **P17** | The explicit \(\Delta^2*C_6\) edge data give positive-definite simplex Grams, isometric shared-face gluings, and identity/half-turn normal return. | **PROVED**, paper §6.1; rational return products **CHECKED**, V05. | S06. Hinge area is \(1/2\), not the area of a distinct equilateral fixture. No global ambient embedding or emergent dimension is assumed. |
| **P18** | Sector-development and deficit-holonomy conventions are inverse; generic rotations detect the distinction. A half-turn endpoint has order-four lifts under \(\mathrm{Spin}(2)\to\mathrm{SO}(2)\). | **DEFINED/PROVED** covering algebra; orientation control **CHECKED**, V05. | S06. An endpoint preimage does not construct a spin structure, coherent path lift, Dirac dynamics, exchange statistics, or an efficient sign-problem solver. |
| **P19** | On a nondegenerate piecewise-Euclidean manifold, signed Regge action, area-weighted absolute curvature, and edge stationarity residual are different quantities. Boundary turning uses \(\pi\). Restricted hinge subdivision and scaling statements hold. | **DEFINED**, with elementary **PROVED** identities and imported geometric conventions [R3–R4]. | S01, S09, S11. \(S_R,M_R\) have scaling degree \(d-2\); \(F_e\) has degree \(d-3\). Zero interior magnitude alone is not a global embedding theorem. |
| **P20** | The analytic \(\partial\Delta^5\) family with \(s_{01}=x\in(1,8/3)\) is realizable and gives \(d_2\varepsilon=2\theta_B-\theta_C-\theta_0<0\). | **PROVED**, paper §7.2. Exact inverse-Gram controls **CHECKED**, V11; full-incidence decimal reconstruction **CHECKED**, N01. | S01's numerical family is strengthened to an analytic proof here. The derivative at \(x=1\) is about a curved sphere. The separate flat-background Freudenthal witness remains REPORTED. |
| **P21** | Appropriate dual-cell Regge Bianchi identities use ordered transported rotations. | **IMPORTED**, [R5], paper §7.2. | S01/S02, S06, S12. An arbitrary hinge word or deliberately inverse-paired word is not the full geometric construction. General integration remains OPEN. |
| **P22** | A nonzero Lorentz-algebra element conjugate to all positive multiples prevents a finite-valued, positive-definite, homogeneous, fully conjugation-invariant magnitude. | **PROVED**, paper §7.3; exact boost witness **CHECKED**, V06. | S01/S07. Does not exclude observer-relative norms, joint-frame formulations, or indefinite invariants. |
| **P23** | For any two nondegenerate Euclidean tetrahedra, the consistent interior or exterior phase satisfies \(\lvert S(J')-S(J)\rvert\le\pi\lVert J'-J\rVert_1\). | **PROVED**, paper §8, using Schläfli. Squared-edge interpolation supplies the required path. | Strengthens S01/S02 `GR-THM-6.1`. No bound on volume prefactor, asymptotic remainder, or degenerate-regime approximation is claimed. No priority claim. |
| **P24** | A positive finite Hilbert-space Gram form gives the Schur residual, span-inclusion criterion, and rank increment formula, including singular preparation blocks. | **PROVED**, paper §9.1; exact rank-one fixture **CHECKED**, V07. | S06, S12/S13, `GR-INT-M4.4`; comparison with S18 §5.4 only. A partial sample does not certify all product preparations. |
| **P25** | Bounded positive \(A\) plus finite \(\operatorname{Tr}(e^{-A})\) implies finite dimension. Boundedness alone does not. Fixed-regulator convergence does not imply uniform convergence. | **PROVED**, paper §9.2, by functional calculus and explicit counterexamples. | S13/S15/S18. The external paper makes a separate cut/uncut argument; this ledger does not attribute the simpler invalid inference to it. |
| **P26** | A synchronous radius-\(r\) update has radius-\(rt\) dependency after \(t\) steps. | **PROVED** by induction, paper §10.1. | S03/S07. A physical speed requires spatial/time calibration; diffusive scaling does not retain a finite speed bound. |
| **P27** | The coordinate \(\ell^1\) gradient cost distinguishes Euclidean-unit gradients by \(1\) versus \(7/5\), and uniform refinement does not remove that anisotropy. | **PROVED** by explicit linear fields, paper §10.2. | S07; imported variational context [R9–R10]. Isotropy and continuum solution convergence require further hypotheses. |
| **P28** | Fixed linear quotient energies are absolutely homogeneous and convex along affine lines; no separated wells arise on that fixed ray. Nonlinear encodings can create two minima. | **PROVED**, paper Appendix A.1. | S01/S02 `GR-THM-8.6`. No general impossibility theorem for symmetry breaking. |
| **P29** | With orthogonal degree spaces, \((d+d^*)^2=\Delta\), parity anticommutes, and the finite index is Euler characteristic. The graded tensor sign is necessary in characteristic zero. | **PROVED**, paper Appendix A.2; tensor control **CHECKED**, V08. | S01/S03/S07. Finite Hodge algebra is not a particle supersymmetry or a mass scale. |

### 2.4 Statement-level alignment

Follow the first column to the statement in the manuscript. Each Lean link names a declaration checked by the standalone command. Its hypotheses determine which part of the statement it supports. Numbered V/N controls belong to the original embedded program. Linked Python test functions are also run individually in this edition.

| Manuscript statement | Lean declaration and terms | Executable evidence and remaining scope |
|---|---|---|
| [P01](paper.md#p01) Repair data | [`repairCost`](lean4/GR002/RestrictionContractivity.lean#L78) sums the weighted residual over a list with rational entries. | Definition in the paper over the reals with strictly positive weights. V01 instantiates it on a cycle. |
| [P02](paper.md#p02) Quotient norm | [`isRepairMin_gauge_invariant`](lean4/GR002/QuotientL1Duality.lean#L147) preserves a rational minimum under translation by an allowed repair. | V01 checks optimality on the triangle. The full real norm and attainment arguments are in §2.1. |
| [P03](paper.md#p03) Primal–dual certificates | [`weighted_l1_strong_duality_exists`](lean4/GR002/StrongLPDuality.lean#L1290) produces an optimal rational repair and annihilating dual witness for any rational matrix and nonnegative rational weights. [`weighted_zero_gap_optimality`](lean4/GR002/QuotientL1Duality.lean#L260) certifies a supplied pair. | V01 checks 375 primal–dual pairs. The manuscript uses finite LP duality for arbitrary real inputs. |
| [P04](paper.md#p04) Weighted triangle | [`cyc_strong_duality_check`](lean4/GR002/StrongLPDuality.lean#L1691) proves an exact unit-weight cyclic example. | V01 covers 125 integer data with each of three weight choices. The arbitrary positive-weight formula follows from the lower bound and saturating repair in §2.3. |
| [P05](paper.md#p05) Repair and closure sequence | [`class_eq_iff`](lean4/GR002/SimplicialComplex.lean#L269) identifies degree-one integral cocycle classes modulo coboundaries. | The exact sequence for general real linear maps with zero composite is proved in §3.1. V02 checks the zero composite for the triangle. |
| [P06](paper.md#p06) Faithful growth | [`restriction_inf_contractivity`](lean4/GR002/RestrictionContractivity.lean#L202) compares rational costs under a cellular inclusion, matching weights and commuting restrictions. | [`test_triangle_attachment_and_loss_cocycle`](code/python/tests/test_f6_relative_kasner_wall.py#L24) checks a face attachment and a restriction. The successor-only equality uses the fixed predecessor map. |
| [P07](paper.md#p07) Hollow and filled triangle | [`ring3_h1_nontrivial`](lean4/GR002/SimplicialComplex.lean#L445) and [`tri3_h1_trivial`](lean4/GR002/SimplicialComplex.lean#L503) distinguish integral cocycles on these complexes. [`delta1_is_3_identity`](lean4/GR002/HodgeDiracSUSY.lean#L36) computes the filled degree-one Laplacian on rational triples. | V01–V02 check the residual and both counting-inner-product spectra. §3.1 identifies the real cohomology groups. |
| [P08](paper.md#p08) Relative extension | [`tri3_omega_not_closed`](lean4/GR002/SimplicialComplex.lean#L471) gives the specific obstruction on the filled triangle. | The general connecting homomorphism and its vanishing criterion use the relative cochain sequence in §3.3. The triangle theorem covers one example. |
| [P09](paper.md#p09) Filtered cohomology | The bounded-filtration convergence result comes from R2. The ledger assigns no Lean proof to convergence. | V10 and [`test_snf_invariants_and_graded_tensor_sign`](code/python/tests/test_f6_relative_kasner_wall.py#L36) check the two integral Smith examples. Their agreement leaves general convergence to the imported theorem. |
| [P10](paper.md#p10) Change of representation | [`cochain_map_contractive_transport`](lean4/GR002/LossCocycle.lean#L36) compares rational costs under compatible, contractive maps with the stated infimum terms. | V03 exhibits changed weights and an enlarged repair image. The inverse-image criterion for reflecting zero and the retraction result are proved in §4.1. |
| [P11](paper.md#p11) Telescoping loss | [`loss_cocycle_additivity`](lean4/GR002/LossCocycle.lean#L26) telescopes the difference of rational costs. [`contractive_transport_loss_nonneg`](lean4/GR002/LossCocycle.lean#L61) gives its sign under contractivity. | V03 checks reweighting. The same subtraction identity over the reals is the proof in §4.2. |
| [P12](paper.md#p12) Retaining a signal | [`weighted_gauge_pairing_invariant`](lean4/GR002/QuotientL1Duality.lean#L214) preserves pairing with a dual witness that annihilates all repairs. | §4.3 proves the weighted direct-sum formula. Annihilation covers its hidden-signal part. The retained block and its norm are supplied separately. |
| [P13](paper.md#p13) Recovery from a report | [`readBack_after_step_iff`](lean4/GR002/HorizonReportFibre.lean#L73) treats full-state recovery after a reversible step. [`no_readBack_of_merge`](lean4/GR002/HorizonReportFibre.lean#L60) excludes a left inverse at a merge. | The factorization of an arbitrary observable constant on fibres is proved in §4.4. Whole-state recovery is one case. |
| [P14](paper.md#p14) Memory of a loop | The two-state minimum is a manuscript proof for deterministic, state-determined output and repeatable traversal. | The lower bound distinguishes the empty history from one loop. V05 tests geometric return only. |
| [P15](paper.md#p15) Failure of descent | The all-positive-step inequality for the private-edge datum is proved in §5.1. | V04 checks the exact fan Gram and four step sizes. [`test_five_triangle_fan_descent_exact`](code/python/tests/test_gr_review_extensions.py#L47) checks the common-edge overshoot and its fixture-specific damping. |
| [P16](paper.md#p16) Local nonlinear exclusion | [`conditional_no_root_in_ball`](lean4/GR002/NonlinearL1Bound.lean#L132) excludes rational roots under a supplied uniform remainder bound, dual box and positive margin. | [`test_nonlinear_certificate_quadratic_1d_fixture`](code/python/tests/test_nonlinear_regge_certificate.py#L106) exercises the scalar quadratic example. A verified derivative budget for the proposed Regge problem remains O01. |
| [P17](paper.md#p17) Metric hinge return | [`star_holonomy_examples`](lean4/WitnessedDifference/MetricInducedReggeHolonomy.lean#L950) gives exact returns for other oriented, glued rational sector stars, including noncommuting returns in distinct planes. | V05 verifies P17’s own six-sector products. §6.1 supplies their shared-face geometry. The imported stars are complementary examples. |
| [P18](paper.md#p18) Orientation and spin lift | The order-four endpoint lift uses the double covering in §6.2. The hinge-star Lean result concerns vector transport. | V05 and [`test_metric_returns_reversal_and_spin2_lifts`](code/python/tests/test_gr_review_extensions.py#L99) cover orientation and endpoint controls. Compatible spin transport and coupled dynamics remain O02. |
| [P19](paper.md#p19) Action and stationarity | [`zero_action_does_not_imply_flat`](lean4/GR002/ReggeFiniteAction.lean#L74) cancels two supplied rational deficits. [`first_variation`](lean4/WitnessedDifference/BoxReggeAction.lean#L150) and [`stationary_iff`](lean4/WitnessedDifference/BoxReggeAction.lean#L212) vary integer zone lengths with fixed boundary in the quarter-turn box model. | The [live Rust producer](code/rust/src/bin/regge_4d.rs) checks a rational 4D proxy and finite geometry. Scaling, boundary turning and simplicial edge stationarity have the terms in §7.1. |
| [P20](paper.md#p20) Scalar nonclosure | [`cayley_menger_d4`](lean4/WitnessedDifference/CayleyMengerSchlafli.lean#L1875) relates determinants for a four-dimensional squared-edge table. It supplies algebra used in checking a metric. | V11 checks inverse Grams at three rational metrics. N01 reconstructs one scalar coboundary numerically. The sign on the whole interval follows from the angle inequalities in §7.2. |
| [P21](paper.md#p21) Ordered Bianchi identity | [`cartan_regge_hinge_holonomy_witness`](lean4/GR002/RaveraDfmCartanRegge.lean#L332) evaluates two boost matrices and a word followed by its inverse. | [`test_ordered_dual_cell_bianchi_word_and_negative_controls`](code/python/tests/test_gr_review_extensions.py#L68) exercises ordered words. The geometric Bianchi identity in §7.2 is imported from R5 and requires appropriate dual cells and transported frames. |
| [P22](paper.md#p22) Lorentz-invariant magnitude | [`no_positive_homogeneous_conjugation_invariant_separating_scalar_on_so13_rat`](lean4/GR002/LorentzNormObstruction.lean#L381) excludes the indicated rational invariant on the formalized Lorentz algebra. | V06 checks the boost scaling. The real obstruction uses homogeneity on that nonzero witness. |
| [P23](paper.md#p23) Tetrahedral phase bound | [`fixed_angle_holder_6`](lean4/GR002/PonzanoRegge6j.lean#L166) bounds a rational fixed-angle pairing. [`discrete_path_action_bound_two_step`](lean4/GR002/PonzanoRegge6j.lean#L191) assumes both step bounds. [`schlafli_rational_d3`](lean4/WitnessedDifference/CayleyMengerSchlafli.lean#L2243) proves a rational Gram-variation identity under symmetry and nonzero diagonal terms. | The squared-edge interpolation, nondegeneracy along it, and real angle integration between arbitrary nondegenerate tetrahedra are the proof in §8. |
| [P24](paper.md#p24) Preparation span | [`schur_zero_iff_connected_in_product_span`](lean4/GR002/GramSchurCompleteness.lean#L408) assumes rational vectors and a solution of the Gram normal equations. [`gram_example_schur_witness`](docs/8_proofs.lean#L1020) is a concrete integer comparison. [`two_filling_gluing_forms`](lean4/Monograph/BoundaryGluing.lean#L35) computes the complex two-filling example and its isometric control. | The [two-form Rust example](code/rust/src/bin/boundary_gluing.rs) independently evaluates both sides of (5.71) on two finite families. V07 and [`test_generated_family_is_not_complete_and_residuals_match`](code/python/tests/test_boundary_filling.py#L29) check residual rank one. §9.1 covers the finite Hilbert-space projector and rank increment, including singular preparation blocks. |
| [P25](paper.md#p25) Cutoffs and dimension | [`two_cutoff_mode_cost_bounds`](docs/8_proofs.lean#L260) bounds two natural-number cutoffs under a specific cost inequality. | The bounded-operator trace implication and the distinction between pointwise and uniform convergence are proved in §9.2. The cutoff lemma concerns a model with an explicit joint bound. |
| [P26](paper.md#p26) Finite propagation | The radius bound is a manuscript induction for synchronous radius-limited graph updates. | [`test_lattice_anisotropy_and_kasner_vacuum_jet`](code/python/tests/test_f6_relative_kasner_wall.py#L55) includes five diffusive-scaling speed controls. Physical units and a continuum speed require additional terms. |
| [P27](paper.md#p27) Directional cost | The manuscript evaluates the coordinate cost on two linear fields and follows it under uniform refinement. | [`test_lattice_anisotropy_and_kasner_vacuum_jet`](code/python/tests/test_f6_relative_kasner_wall.py#L55) checks axis cost 1 and rotated cost 7/5 on five meshes. Isotropic convergence remains O04. |
| [P28](paper.md#p28) Fixed quotient energy | [`linear_energy_convex`](lean4/GR002/LinearEnergy.lean#L122) treats the rational scalar function given by a nonnegative coefficient times the absolute value. | Appendix A.1 supplies the general affine-line quotient argument and the nonlinear two-minimum counterexample. |
| [P29](paper.md#p29) Grading and index | [`hodge_kernel_iff_harmonic`](lean4/GR002/HodgeComplexGeneral.lean#L137) characterizes the kernel of the rational degree-one Laplacian. [`hodge_filled_triangle_witten_index`](lean4/GR002/WittenSpectralPairing.lean#L101) treats the filled-triangle mode count. | V08 and [`test_snf_invariants_and_graded_tensor_sign`](code/python/tests/test_f6_relative_kasner_wall.py#L36) check the tensor sign. Appendix A.2 proves the stated finite graded operator and index identities. |

The reading route also uses [`finite_connected_potential_iff`](lean4/WitnessedDifference/ClockComparison.lean#L188). It starts with registered clocks, matched event pairs and a connected graph with reversible offsets. The conclusion concerns choosing origins. [`triangle_inconsistent`](lean4/WitnessedDifference/ClockComparison.lean#L303) supplies the three-edge counterexample. Neither statement constructs the relata. For the corresponding hinge calculation, [`ungluable_five_asymmetric_sectors_rejected`](lean4/WitnessedDifference/MetricInducedReggeHolonomy.lean#L822) checks why locally accepted sector data still need compatible shared faces. For the quantum comparison, [`regular_fixture_arithmetic_equals_one_sixth`](lean4/GR002/PonzanoRegge6j.lean#L69) evaluates one Racah fixture. Its arithmetic is independent of the global phase estimate.

## 3. Mathematical improvements made in this consolidation

The paper is a connected argument rather than a concatenation of the earlier files. The following steps are reconstructed or strengthened in this edition. “Here” describes where the proof is supplied, not a claim of novelty in the literature.

1. **One quotient contains two obstruction types.** P05 connects the residual quotient to actual cohomology and the successor's image through a canonical short exact sequence. This replaces ambiguous uses of “cohomological obstruction” for nonclosed data.
2. **Weighted cycle optimization is explicit.** P04 proves the minimum-weight-edge formula and identifies exactly when the earlier equal-residual fit is optimal.
3. **Preservation is a quotient question.** P10 gives the exact preimage criterion for reflecting zero. It detects the case where raw coordinates are retained but the repair image has grown.
4. **One triangle connects growth, topology, and spectrum.** P07 proves that these can change independently of the old optimization residual. This retains the valid finite content of the earlier mass-gap language.
5. **Damping is not a universal repair of coexact descent.** P15 supplies a datum for which every positive step along the specified quadratic-gradient direction increases absolute residual.
6. **The scalar Regge counterexample is analytic.** P20 proves a full interval of valid metrics with nonzero scalar coboundary, rather than relying on a numerical tolerance at one metric.
7. **The tetrahedral phase estimate is global.** P23 constructs a positive-definite, coordinate-monotone path by interpolating squared lengths. The earlier path-existence condition is discharged for all nondegenerate Euclidean endpoint tetrahedra.

### P20 angle derivation retained for audit

For \(d=8-3x\), the inverse of the paper's Gram matrix has

\[
(G^{-1})_{11}=\frac8{xd},\qquad
(G^{-1})_{14}=-\frac2d,\qquad
(G^{-1})_{44}=\frac{4(3-x)}d.
\]

Hence the interior angle at hinge \((0,2,3)\) satisfies

\[
\cos\theta_B=-\frac{(G^{-1})_{14}}{\sqrt{(G^{-1})_{11}(G^{-1})_{44}}}
=\sqrt{\frac{x}{8(3-x)}}.
\]

For the opposite pair of vertices \(0,1\), use the dual-basis normal \(n_0=-\sum_i v^i\), \(n_1=v^1\). The required sums are

\[
\|n_0\|^2=\|n_1\|^2=\frac8{xd},\qquad
-n_0\cdot n_1=\frac{2(4-3x)}{xd}.
\]

Thus \(\cos\theta_C=(4-3x)/4\), with its sign preserved even for \(x>4/3\). The paper supplies the simplex incidence count and strict inequality. No scalar-angle averaging substitutes for the geometry.

## 4. Migration of the earlier ledgers

The following dispositions preserve historical traceability without transferring verification labels from unsupplied artifacts. The source ledgers' theorem names, paths, and test totals remain reports of their own snapshots.

### 4.1 Core constraint-closure ledger (S02)

| Legacy IDs | Disposition in this edition |
|---|---|
| `GR-THM-1.1` | Retain nilpotency of cellular/simplicial boundary and coboundary maps; used in P05–P09 and P29. |
| `GR-THM-2.1` | Retain the positive-area zero-deficit criterion in P19. Additional local-flatness claims need the manifold and geometric hypotheses; global embedding is separate. |
| `GR-THM-3.1` | Conditional local-star variation: at stationarity, a specified shared-coordinate variation can yield \(-\sum_w\varepsilon_{vw}\widehat e_{vw}=0\). A generic curved star need not admit one simultaneous Euclidean vertex embedding. Not retained as a general gauge identity. |
| `GR-THM-3.2` | Split: abelian \(F=dA\) gives \(dF=0\); explicitly symmetric cancellations remain finite examples. Universal scalar Regge closure is RETIRED AS STATED; the revised source already retires its general linearized subclaim. P20 supplies a fresh analytic family; P21 retains geometric Bianchi. |
| `GR-THM-4.1`; `GR-DEF-4.2` | Retain as P02. The word “closure” in the old optimization definition meant exact repairability; distinguish it from successor closure in P05. |
| `GR-THM-5.1`; `GR-THM-5.2` | Retain as P03, with a general annihilator and the narrower incidence/circulation interpretation. The full LP existence theorem is not claimed as freshly mechanized. |
| `GR-THM-6.1` | Fixed-angle Hölder and Schläfli path bounds retained; the endpoint statement is strengthened by P23's explicit admissible path. |
| `GR-THM-8.3` | Retain P12. On the source's regular \(\partial\Delta^4\) fixture, the reported direct-sum scalar cost is about \(51.8061411\), not its earlier doubled value. That fixture is not rerun here. |
| `GR-THM-8.4` | Retain rational certificate mathematics in P03. Correct the implication that Gauss–Jordan elimination alone solves an LP. The referenced solver implementation is REPORTED. |
| `GR-THM-8.5` | Retain P07/P29; no physical SUSY inference. |
| `GR-THM-8.6` | Retain P02/P28 with convexity, not strict convexity, and the zero-ray exception. |
| `GR-THM-8.7` | Retain and strengthen the finite descent counterexample in P15. The behavior of the subsequently repaired engine remains REPORTED. |
| `GR-QRN-7.1`–`7.5` | Keep retired as physical derivations: forced Standard Model group, derived 246 GeV scale, the angle-number SUSY scale, the proposed fine-structure constant, and isolated edges as cold dark matter. See §4.4. |

### 4.2 Current M4 integration rows (S02, S06, S12)

There are nine integration rows, including `M4.3b`. Their historical execution status is **REPORTED** here. Where this edition reconstructs their elementary content, a separate P/V identifier above records the new evidence.

| Legacy ID | Retained content | Remaining boundary |
|---|---|---|
| `GR-INT-M4.1` | Finite \(GL_2(\mathbb Q)\)/Borel transport, tree gauge, gauge-trivial/flat-nontrivial/curved distinctions, two-stage dressing, and a finite DGA identity. | Finite invariance, completion import, and structural import (`QM-207`–`211`) are separate. General Lorentz/spinor dynamics and `TFQ-1137` remain OPEN. |
| `GR-INT-M4.2` | Report fibres, reversible readback, factorization, and the Hadamard matrix \(K^2=2I\). | An unrestricted integer-linear inverse needs \(1/2\); inversion on the image is a different problem. Finite fibre/refinement counts do not establish black-hole physics. P13 retains the general report theorem. |
| `GR-INT-M4.3` | Diamond diagnostics can have zero Hasse mismatch and nonzero shared-past mismatch. | Preserve the unsigned-fit counterexample: a label swap changes that fit from 0 to 4. The different signed adapter does not repair this diagnostic. |
| `GR-INT-M4.3b` | Signed triangular adapter, two tetrahedral cofaces, a constant dual witness, and coordinated orientation covariance. | One adapter only. Equal spreading needs equal weights (P04); an arbitrary newly chosen LP minimizer need not transform covariantly. General simplicial/presheaf coupling remains OPEN. |
| `GR-INT-M4.4` | Product vectors \(e_1,e_2,e_1+e_2\), connected vectors \((2,1,0),(2,1,1),(0,0,2)\), rank-one residual Gram. | P24/V07 reconstruct the exact finite calculation. Unexamined fillings and the physical boundary-algebra bridge remain OPEN. |
| `GR-INT-M4.5` | Attachment can expose nonclosure without reducing old cost; restriction can conceal new defects. | P05–P08 retain the rigorous core. General gluing and arbitrary attachment repair require declared maps, compatibility, and diagnostics. |
| `GR-INT-M4.6` | A finite Lorentzian hinge-star/Dirac fixture retains nonidentity boost despite a vanishing surrogate; joint frame/spinor/connection covariance is reported. | Full \(\mathrm{Spin}^+(1,3)\) dressing, a justified deficit enclosure, and `TFQ-1137` remain OPEN. Changing the connection alone is not a joint frame transformation. |
| `GR-INT-M4.7` | Finite Kasner scalar-ODE fixtures and a negative control. | The scalar equation \(u''=(10/9)u^4\) does not impose the extra vacuum first integral \((u')^2=(4/9)u^5\). No four-dimensional Regge solve or convergence theorem follows. |
| `GR-INT-M4.8` | Finite diagonal-clock surrogate, low-energy stabilization, counting bounds, and a truncation that loses a constraint partner. | Fixed finite surrogate is not the limiting null-cone clock; the joint cutoff/domain obligation `D.1` remains OPEN. |

The source also reports a curved-hinge Dirac action \(-1+\sqrt2/4\) invariant under a joint transformation and a different result after changing only the connection. These numbers are not newly checked in this edition. The six-sector Euclidean construction in P17 is a separate, fully specified example.

### 4.3 Big-bang/GTOC ledger (S05)

| Legacy IDs | Disposition |
|---|---|
| `BB-C1`, `C7`–`C9`, `C13`–`C14`, `C17`–`C18`, `C22` | Supplied terms or interpretation: “no container,” first cut, precedence, chosen cost, exchange characters, geometry, family/scale indices. Not promoted to emergent physical theorems. |
| `BB-C2`–`C6`, `C20`, `C26`–`C28`, `C30`–`C32` | Finite algebra retained where covered by P02, P05–P06, P10–P13. Open implies nonexact; exactification must change the relevant image or preservation terms. The unit-cost lower bound needs a zero-separating integer-valued cost and an attainable unit residual. |
| `BB-C10`–`C12` | Retain the triangle's distinct old cost, newly exposed closure defect, and separately allowed repair as P04–P08. Attachment alone is not a repair. |
| `BB-C19`, `C23`–`C24`, `C29` | Higher-degree finite fixtures remain REPORTED, with their stated incidence/degree hypotheses. String, gerbe, or M-theory interpretation is OPEN. |
| `BB-C25` | Bounded \(\mathbb F_2\) searches in degrees 1–62 are REPORTED, not a universal dimensional theorem or fresh replay. |
| `BB-C15` | Retain the counterexample to dimensional forcing: a two-dimensional angular deficit does not force a third spatial dimension. |
| `BB-C16` | OPEN bridge from primitive difference to a selected four-dimensional metric carrier, signature, action, and dynamics. |
| `BB-C21` | Imported complexity statements apply to their specified instance families. They do not make a single fixed fixture NP-hard or establish a DDA/meron/bosonization solver. No new complexity claim is made by this paper. |

The named upgrade obligations retain these historical dispositions:

| Legacy upgrade | Proof-ledger identifier | Current disposition |
|---|---|---|
| `BB-U1`, `BB-U3`, `BB-U4`, `BB-U7` | `PL-GTOC-BB1`, `BB3`, `BB5`, `BB8` | Source-reported discharge in finite scope; no new formal run. |
| — | `PL-GTOC-BB2` | Retired dimensional-forcing inference. |
| `BB-U2` | `PL-GTOC-BB4` | Partial: split embeddings; arbitrary nonsplit growth remains OPEN. |
| `BB-U5` | `PL-GTOC-BB6` | OPEN typed Regge carrier/map and physical bridge, related to `TFQ-1137`. |
| `BB-U6` | `PL-GTOC-BB7` | Partial finite evaluator refinement; general Čech/Postnikov descent and coupling remain OPEN. |
| `BB-U8` | `PL-GTOC-BB9` | OPEN differential-cohomology/gerbe realization with gauge and quantization conditions. |
| `BB-U9` | `PL-GTOC-BB11` | OPEN wider runtime domains, sparse proof-carrying minimum-distance computation, and formal refinement. |
| `BB-U10` | `PL-GTOC-BB12` | Partial generic lower bound; uniform formal simplex incidence and open unit witness remain OPEN. |

No `PL-GTOC-BB10` is present in the supplied ledger; none is invented here.

### 4.4 Earlier toy and physical claims (S03, S09, S10)

| Legacy IDs / idea | Disposition and surviving content |
|---|---|
| `HELL-C0`–`C2`, `C4`–`C5`, `C23`–`C25`; `HELL-W0`, `W2C`, `W2F`; `HELL-META` | Retain adopted definitions and scoped finite identities, including noncancellation, admissibility under supplied representation data, Hodge algebra, update reach, and a telescoping series conditional on its chosen ansatz. A candidate-generation rule is not evidence for its candidates. |
| `HELL-C3`: fixed-angle phase closure implies zero charge | RETIRED AS STATED. Closure gives \(\theta\sum_iq_i\in2\pi\mathbb Z\). Three unit charges at \(\theta=2\pi/3\) close with total charge 3 (V09). Closure on an open angle interval forces zero total; a fixed irrational-angle alternative additionally needs an arithmetic restriction on total charge. Arbitrary real charges do not satisfy that alternative. |
| `HELL-C5A`; `HELL-W2B`: rank drop or stiffness yields mass/inertia/Higgs/W–Z–photon spectrum | Retain the declared topological or operator calculation only. P07 shows exactly what a finite gap can mean. Physical units, dynamics, and identification are absent. |
| `HELL-C4A`–`C4B`, `C18A`, `C20`–`C22`; `HELL-W1`–`W4`, `W5` | Finite fixture or distance reports, without a derivation of four-dimensional chirality, Einstein dynamics, physical SUSY, or particle masses. The compact `W1`–`W4` grouping does not erase the distinct suffixed `W2B`–`W2G` corrections. |
| `HELL-C6`–`C9`, `C11`–`C12`, `C19`; matching `GR-QRN` rows | RETIRED physical derivations: generations selected through an imposed \(\mathbb Z_3\), Standard Model group from boundary counts, injected Higgs potential, hard-coded 246 GeV scale, unsupported hypercharge assignments, free Yukawa parameters, and a scale built from \(v\times360\). The numerical angle-unit convention is not a physical scale derivation. |
| `HELL-C10`, `C13`–`C18`; `HELL-W2D`, `W2G` | Unsupported identification with weak bosons, \(\alpha\), neutrino masses, dark matter/energy, black holes, or unique Hawking behavior. Any explicitly supplied Boolean diagnostic remains only that finite diagnostic. |
| `HELL-W2E`; Regge-wall \(\alpha\) conjecture | The boundary-inclusive count \(6+18R\) used an interior full-turn convention at a boundary. Correct flat-disk total turning is \(2\pi\). A post-hoc polynomial near 137 is not a QED derivation. |
| Archive `42_alpha_from_topology.py` (anomalon_archive 3c19f4d9, AuthorityEffect None) | Quarantined, no physical claim. The [verbatim copy](code/python/42_alpha_from_topology.py) asserts \(a=3/\pi\) and a \(4\pi\) spreading without derivation. The [Rust re-derivation](code/rust/src/alpha_from_topology.rs) bounds \(\pi\) by Machin partial sums and gives exact rational intervals: \(D=1-9/\pi^2\in[0.0881093472189600570,\,0.0881093472189600571]\), \(4\pi/D\in[142.622445983291126322,\,142.622445983291126323]\), \(4\pi^3+\pi^2+\pi\in[137.036303775878432559,\,137.036303775878432560]\). [Tests](code/rust/tests/alpha_from_topology.rs) show both candidate values lie outside CODATA 2022 \(\alpha^{-1}=137.035999177(21)\) by more than \(10^4\sigma\); the appendix value is 2 to 3 ppm high. |
| Isolated edge as a persistent obstruction / dark matter | An arbitrary one-cochain on an isolated interval is exact: choose endpoint potentials with the required difference. No noncontractible cycle is present. A dark-matter claim would independently require stress-energy, dynamics, clustering, and an equation of state. |
| A linear quotient necessarily generates a double well | RETIRED for the fixed linear ray. P28 gives the exact conclusion and a nonlinear encoding that changes its premises. |

### 4.5 Historical reviews and implementation plans (S11–S17)

The audit findings are preserved as historical reports:

| Historical bundle | Disposition |
|---|---|
| `OMC-GR-2026-11-26-01`, `02`, `03`, `05`, `06`, `08`, `14` | Discharged in the run reported by S13; underlying artifacts were not supplied for this consolidation. |
| `OMC-GR-2026-11-26-04`, `07`, `09`, `10`, `11`, `12`, `13`; `OMC-GR-2026-11-27-15` | Partially discharged in that historical snapshot. Current mathematical content is governed by the P claims above. |
| `OMC-GR-2026-11-27-16`–`20` | Open in that snapshot. Do not infer the present repository state without inspecting it. |
| `TFQ-1134` | Reported formal proof in a \(2\times2\) rational boost plane; not a general four-dimensional theorem. |
| `TFQ-1135` | Lowered to prose; general dressed affine transport is not supplied as a 4D Lean theorem. |
| `TFQ-1136` | Scoped hinge computation; inverse-word cancellation is not the complete simplicial Bianchi construction. |
| `TFQ-1106` | Scoped two-stage Borel computation; cited Lean construction is one fixed triangle. |
| `TFQ-1130`, `TFQ-1131` | Narrow finite controls, not general \(SU(3)\) Gribov resolution. |
| `TFQ-1137` | OPEN: edge-derived 4D Regge transport with curved-hinge \(\mathrm{Spin}^+(1,3)\) dressing preserving the coupled discrete Dirac action. |
| `ReggeWdwCore.lean` and eleven Tier-D scaffolds | Quarantined source artifacts. Names or tautological declarations do not serve as proof citations. |
| S14 refactor plan and S17 package configuration | Architecture and dependency information; static/collection statements are not runtime verification of the mathematical functions. |
| S15 prompt sequences 1–10 | Research proposals, not theorem receipts. A requested Lean theorem name does not establish existence or correctness. |
| Later module listings in S16 versus older absence reports | Documentation evolution. No fresh execution and no basis for reasserting an already corrected absence as a current defect. |

Four proposed tests/statements in the planning material need explicit correction:

1. General density-matrix marginal feasibility has positive-semidefinite constraints and is generally an SDP. It is an LP only after an appropriate classical/diagonal restriction or explicit polyhedral approximation.
2. Vanishing third-order Sorkin interference does not imply pairwise decoherence. For a quadratic measure, the third-order inclusion–exclusion terms cancel even when second-order interference remains.
3. Determinant sign alone does not certify the desired Lorentzian inertia in four dimensions; a signature/inertia check is needed.
4. For the same finite linear repair image and positive norms, exact \(\ell^1\) quotient zero and exact \(\ell^2\) projection residual zero are equivalent. A proposed exact test with zero of one and nonzero of the other cannot succeed under those terms.

### 4.6 The external null-cone proposal (S18)

**Identity:** Venkatesa Chandrasekaran, *An algebraic quantization of gravity from the null cone*, arXiv:2611.34924v1, 83 pages. The title-page date is 23 November 2026 and the arXiv header date is 25 November 2026. DOI: [10.48550/arXiv.2611.34924](https://doi.org/10.48550/arXiv.2611.34924). The attached PDF hash matches the hash recorded in the supplied audit.

Chandrasekaran supplies the physical construction in [§9.3 of the monograph](paper.md#null-cone). Equation references follow arXiv v1 of 25 November 2026. The version history lists v4 on 9 December 2026. The equation audit and examples here apply to v1. The Omega Codex review supplies a conditional reconstruction and a native comparison. This monograph adds an exact complex two-form calculation for (5.71). [Pinned v1](https://arxiv.org/abs/2611.34924v1) · [Version history](https://arxiv.org/abs/2611.34924)

| Location / audit IDs | Accurate disposition |
|---|---|
| §3, (3.25f)–(3.27) | The expanding caustic-free ray supplies an affine-invariant clock. [Native characteristic evolution](code/rust/src/null_cone/characteristic.rs) tests prescribed data. A derivation of Lorentzian geometry remains O07. |
| §4, (4.32)–(4.34) | The single-angular-channel amplitude sums radial modes. The [native replay](code/rust/src/null_cone/replay/analytic.rs) checks truncation and small-coupling behavior against Python. |
| §5.1, pp. 35–38 | The clock spectral projection is part of a cutoff-removal argument. Footnote 18, p. 37, explicitly labels a classical-estimate substitution for the exact noncommuting clock matrix element as heuristic. P25 preserves the uniformity/domain distinction. |
| §5.2, equation (5.21), and subsequent cut/uncut argument | The proposal bounds an area operator and separately argues for finite dimension. Do not attribute “bounded area alone implies finite dimension” to the author. Finite trace is an additional premise in P25. [`cauchy_schwarz_area_clock_bound`](docs/8_proofs.lean#L112) proves the natural-number implication from supplied clock, area and cutoff inequalities. |
| §5.4, p. 50, (5.70) | A Gram form describes filling-state inner products and rank. P24 is a finite linear-algebra comparison. |
| §5.4, (5.71)–(5.74) | Gluing/Hilbert–Schmidt identification and product-preparation completeness support the proposal's factorization conclusion. P24 does not establish these physical premises. |
| §5.3, (5.67c)–(5.69) and §6, (6.11)–(6.14) | The [local spin and ghost contractions](code/rust/src/null_cone/schwarzschild.rs) and [plane-wave response](code/rust/src/null_cone/plane_wave.rs) evaluate specific terms. [`sen_log_coefficient_and_fn23_consistency`](docs/8_proofs.lean#L140) proves the cleared-denominator identities. Full saddle control and a conserved renormalized coincidence limit are inputs to a general conclusion. |
| `G1`–`G6`; `C1`–`C18`, including `C7a/b/c`, `C8a`, `C9a`, `C12a/b`, `C13a` | Identifiers of the source-reported audit bundle, not newly supplied proof artifacts. |
| `O1`–`O6` | Unresolved representation, domains/uniform limits, joint cutoff, trace, completeness, and renormalized-smearing obligations. |
| `W1`–`W8` | Withdrawn audit objections remain withdrawn. In particular, the spectral-calculus objection `W7` and overbroad baby-universe/trace objection `W8` are not revived. |
| `DER-12800`, `DER-12802` | Finite report-fibre models; P13 retains their abstract mathematics without astrophysical conclusions. |
| `DER-12801` | Finite HaPPY comparison; the reported 340/40 mincut split is not a continuum Ryu–Takayanagi theorem. |

## 5. Active construction obligations

The main paper is complete as a finite mathematical synthesis. These obligations identify what a stronger physical or computational claim would require. They are not hidden hypotheses of the already proved finite results.

| ID | Target | Concrete completion criterion |
|---|---|---|
| **O01** | Certified nonlinear Regge solve or exclusion | Specify the edge-length domain, boundary data, action, and equation residual; derive a valid Jacobian and uniform remainder enclosure; produce a positive bound in P16 or a validated existence certificate. User-supplied derivative bounds alone do not close this obligation. |
| **O02** | Geometric transport coupled to spinor dynamics | Derive hinge transports from the same metric, construct compatible frame paths and spin lifts, and prove the coupled action transforms as claimed. Covers the general content of `TFQ-1137`. |
| **O03** | Physical preparation completeness | Specify the boundary state space, positive form, admitted preparation operations, and gluing map; prove exhaustion or produce an admissible state outside the claimed span. A finite sampled residual only answers the sampled question. |
| **O04** | Continuum and isotropic limit | State mesh families, weights, interpolants, topology, compactness, consistency, and convergence target; establish the needed limit theorem and preservation of observables. A finite residual sequence or a vanishing scalar ODE error alone is insufficient. |
| **O05** | Limiting clock and finite-dimensionality argument | Supply common operator domains, constraint-preserving truncations, joint-cutoff control, the required trace bound, and regulator-uniform estimates. Connect the finite surrogate to the actual proposed clock. |
| **O06** | General structural growth/descent | Specify nonsplit attachments, extension/restriction maps, repair spaces, and retained diagnostics; certify any claimed decrease. Extend bounded field-specific computations only with the necessary coefficient and incidence arguments. |
| **O07** | Selection of physical terms from the primitive program | Construct the bridge selecting carrier, dimension, signature, metric, action, and physical readout from earlier admitted structure. These remain explicit inputs in the present paper. |
| **O08** | Fermion-sign computational result | Name the family of amplitudes or Hamiltonians, allowed transformation, required observable accuracy, and resource measure; demonstrate exact preservation and the claimed complexity/variance improvement. A negative loop, memory lift, or spin covering calculation alone does not close this target. |

An acceptable next experiment can close one obligation on a limited family. It need not assert a universal physical theory. A negative result is also useful when it specifies which premise or readout cannot be preserved.

## 6. Verification of the original consolidation and the standalone edition

### 6.1 Original finite replay

The replay below uses only the Python standard library. It was executed with Python **3.12.16**. All assertions completed successfully. It contains **11 exact check groups**, including **375 triangle primal–dual cases**, plus one separately identified floating-point geometric crosscheck. These groups are arithmetic controls, not a count of independently proved universal theorems.

| Check | What was actually verified | Arithmetic |
|---|---|---|
| **V01** | All 125 integer triples in \([-2,2]^3\), each with weights \((1,1,1),(1,2,3),(3,1,2)\): potential, residual, dual feasibility, and zero objective gap. | Exact `Fraction`; 375 cases. |
| **V02** | \(ED=0\), ranks, both triangle Laplacians, and a basis of hollow-triangle eigenvectors. | Exact. |
| **V03** | Reweighting loss telescopes; allowing the identity repair removes a previously nonzero scalar datum. | Exact elementary controls. |
| **V04** | Five-fan Gram, common-edge \(5\to20/3\), its \(1/7\) cancellation, and the private-edge formula at four positive steps. | Exact. The all-step assertion follows from P15's proof. |
| **V05** | Six-sector identity and half-turn products, positive normal Gram determinants, and generic rotation distinct from its inverse. | Exact. |
| **V06** | Lorentz-algebra membership, metric preservation, and boost conjugation \(N\mapsto2N\). | Exact. |
| **V07** | Orthogonal preparation projector, full three-filling residual Gram, residual rank 1, combined rank 3. | Exact. |
| **V08** | Graded tensor differential squares to zero; unsigned version has the nonzero cross term. | Exact. |
| **V09** | Three copies of a primitive cube-root phase multiply to 1 with charge sum 3. | Exact arithmetic in \(\mathbb Q(i\sqrt3)\), represented by pairs. |
| **V10** | Two 2-by-2 integer matrices have Smith invariants \((1,4)\) and \((2,2)\). | Exact determinant and entry-gcd calculation. |
| **V11** | Three rational metrics: Gram positive definiteness, determinant formula, inverse-Gram dihedral cosine squares and signs. | Exact. A finite control of P20's analytic proof. |
| **N01** | Independently enumerate all six four-simplices and all 20 triangle hinges of \(\partial\Delta^5\); reconstruct deficit angles and compare the scalar coboundary with P20's formula at \(x=121/100\). | Floating `acos`/`sqrt`, tolerance \(10^{-12}\), explicitly not an interval certificate. |

N01 returned both the incidence reconstruction and formula as **−0.24457065100482644**, with an observed floating difference of **0.0**. The theorem's strict sign rests on the analytic inequalities in P20, not on the equality of rounded outputs.

The original two-file consolidation ran the embedded Python program. Its scope excluded the repository-wide test suite, Lean builds, historical Rust searches, the Lorentzian Dirac fixture, the Kasner mesh experiment, and the null-clock implementation. The reported historical totals—such as 286 Python passes, 11 skips, and 20 Lean theorems in S02—belong to S02. The manuscript's proofs were additionally checked for algebraic, geometric, and provenance consistency; that review is not machine formalization.

### 6.2 Replay instructions

Copy the single Python block in §8 to a file and run it with Python 3.12 or newer, without optimization flags that disable assertions. It needs no external packages and does not access files or the network. Its JSON result distinguishes exact controls from the floating reconstruction. The embedded program is the executed program; its digest is recorded after the source inventory.

### 6.3 Standalone replay

From the paper folder run `python scripts/verify_monograph.py` after the [dependency setup](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/README.md#standalone-replay). The runner checks the source fingerprints and statement links, runs the §8 code with assertions enabled, and runs the Python cases linked in §2.4. It builds the Lean 4.33.0 monograph target, checks the local null-cone audit separately, and prints the axiom dependencies of the cited declarations.

The Cargo step builds the local [Regge producer](code/rust/src/bin/regge_4d.rs) and compares its fresh JSON with the [stored fixture](code/rust/fixtures/regge_4d_receipt.json). The existing [Python domain checker](code/python/application/regge/rust_parity.py) independently recomputes the orthogonal simplex volume, the closed boundary counts, the 16-child volume sum, the single-cell simplicity and closure checks, and an inverse-paired holonomy. Its other receipt flags remain producer-reported. The rational gravity proxy uses squared areas and a rational holonomy defect. The actual angle-weighted classical action is unevaluated in this replay.

The same runner executes the [reviewers’ Rust package](code/rust/README.md), checks nine source passages against the pinned transcription and compares every one of its 41 numerical or exact rows with the original Python comparison. It also requires the new gluing example to recover the rank-one difference printed in [§9.3](paper.md#null-cone) and to agree on all four complex pairings after the omitted components are set to zero. These two results use separate state and operator inputs. The [Rust user guide](code/rust/README.md) gives the commands and input convention.

## 7. Source inventory and edition fingerprints

All 18 supplied source files were included in the consolidation inventory. The Markdown/text sources were reviewed for their relevant mathematical, physical, implementation, and historical content. The external PDF was examined for the comparisons described in §4.6. Original attachments were not edited.

| ID | Supplied file | Role | Bytes |
|---|---|---|---:|
| **S01** | [constraint_closure_and_the_l1structure_of_physical_law(1).md](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/constraint_closure_and_the_l1structure_of_physical_law.md) | Current core manuscript; finite quotient, geometry, and corrected physical scope. | 64,211 |
| **S02** | [constraint_closure_and_the_l1structure_of_physical_law_claim_ledger.md](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/constraint_closure_and_the_l1structure_of_physical_law_claim_ledger.md) | Current core ledger and M4 integration history. | 42,373 |
| **S03** | [constraint_closure_l1_toy_model_claim_ledger(2).md](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/constraint_closure_l1_toy_model_claim_ledger.md) | Earlier HELL claims; dispositions retained in section 4.4. | 6,266 |
| **S04** | [big_bang_and_the_gtoc_universe.md](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/big_bang_and_the_gtoc_universe.md) | Finite cochain growth, obstruction, and physical bridge proposals. | 45,352 |
| **S05** | [big_bang_and_the_gtoc_universe_claim_ledger.md](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/big_bang_and_the_gtoc_universe_claim_ledger.md) | BB claims and PL-GTOC upgrade obligations. | 13,383 |
| **S06** | [REGGE_WALK.md](docs/regge_walk.md) | Metric return constructions and scoped integration examples. | 24,312 |
| **S07** | [scaling_limits_on_l1_causal_lattice.md](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/scaling_limits_on_l1_causal_lattice.md) | Transport, norms, propagation, grading, and continuum conditions. | 21,246 |
| **S08** | [spectral_sequences_growth_filtration(1).md](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/spectral_sequences_growth_filtration.md) | Growth filtration, relative obstruction, and spectral-sequence scope. | 15,689 |
| **S09** | [regge_wall_alpha_conjecture(1).md](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/regge_wall_alpha_conjecture.md) | Regge-wall proposal and boundary/constant corrections. | 14,632 |
| **S10** | [salvage_assessment_20260802(1).md](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/salvage_assessment_20260802.md) | Early salvage assessment and physical-claim withdrawals. | 9,821 |
| **S11** | [GR_REVIEW_2026-11-26(1).md](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/GR_REVIEW_2026-11-26.md) | Historical mathematical/physical audit. | 34,024 |
| **S12** | [SOURCE_TRIAGE_2026-11-28.md](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/SOURCE_TRIAGE_2026-11-28.md) | Source hierarchy, narrowed formal claims, and open TFQ-1137 bridge. | 26,254 |
| **S13** | [panep_math_phys_review.md](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/panep_math_phys_review.md) | Historical audit, external-paper comparison, and reported receipts. | 69,340 |
| **S14** | [gr_py_refactor.md](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/gr_py_refactor.md) | Refactor and verification plan; not executable evidence. | 82,735 |
| **S15** | [progressive_prompt_sequences.md](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/progressive_prompt_sequences.md) | Planned research tasks; corrected theorem requests. | 48,095 |
| **S16** | [llm.txt](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/llm.txt) | Later organizational map and intended scope. | 29,914 |
| **S17** | [pyproject(20261210-063723).toml](pyproject.toml) | Package/dependency configuration, not a test result. | 1,977 |
| **S18** | [3_paper.md (text of the PDF)](docs/3_paper.md) | External Chandrasekaran proposal; comparison scope in section 4.6. | 1,979,526 |

### Original attachment hashes

| ID | SHA-256 of the original attachment |
|---|---|
| S01 | `7247a5b4dd1b0b1f40d67253997a8ec79e5a7e02a0d94ebfbd6de765ea3b3dad` |
| S02 | `ed0a4ae5d42544380ea0bdc33c1ce7e3208b4f6fdf453b920b6070bccc073fa9` |
| S03 | `9b84993fd9d4ac8a38f060faa23f27bfd26b12564eb4415287b7f5fb1ef8b8be` |
| S04 | `076b48948e2379a917b01fb8c2039963833ae0e0866fb66ff5d679b33c785fd5` |
| S05 | `72e1b8933a6c3a19a957340f10b94d9251b50961a7b3be732d4c719250b50ab3` |
| S06 | `5b059d89d219b244833fdc93df2423a521efa0d0c52f8802413cc5e066789a46` |
| S07 | `38ca0ee2540c12ac230e5bd16541d0cc68f116580be4253e40ee1337e93ada31` |
| S08 | `21d93d895ef4c83f781b819e52ab2568d69caaec05a55e51873ee45b0487a1ba` |
| S09 | `8e8f7b8b3fa2c8300cba6db45763e79f9d909485490b1b53e8a885eed43896c8` |
| S10 | `203b8055813b882221d1daca3aa97fdb47f46167d95af91d09141d53e9f6121d` |
| S11 | `ceabdf945cb90316820f22f081c95cfa1f48d502051191a59d6869d0c4baa9f5` |
| S12 | `909cdd583480b80e8057434a70f4c7728f9bf0362e17c82f2d670c2b3cb86bdc` |
| S13 | `bd8ccd33295edc1adbad13b7fb597f5ec8bd342502ffee85088fc00e6a69c47d` |
| S14 | `6b46fbed75035427a926eb0e0ccf77c1be9784b754586026d677a5aac64f1fc0` |
| S15 | `497c1a366c3715748e1a7192757667285f917ff2719cfd7dd77589d439c189f5` |
| S16 | `e9680b01d64dacdeed8a9ceccd224e7f13f60417e6c0565a342258399f4dadf5` |
| S17 | `b7a783b931d7a0fcebcc139985cde11f286d4458a20a1e67c03fad1f42a81d26` |
| S18 | `d17caccbee57cfbee6fc2eeed2e5a53467c9401be979fd2952aa2bf92d5443af` |

### Standalone additions and code families

| Material | Place in this edition |
|---|---|
| [Hector’s Bucket 001](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/ideas/hectors_bucket_001_comparison_of_comparisons.md) and [Carlo Rovelli’s *Partial observables*](docs/partial_observables.pdf) | Later sources for the reading route. The satellite/base pairing in Rovelli §III gives a physical example of the correspondence Hector asks about. |
| [PO-035 zero-container note](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/ideas/po035_zero_container_relational_spacetime.md) | Sourced ideas from [`090_zero_container_relational_spacetime_and_witness_holonomy`](https://github.com/dbccpage/omega_codex/tree/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/090_zero_container_relational_spacetime_and_witness_holonomy). The rows in §10 keep `REQUIRES_CORRECTION` and sit outside P01–P29. |
| [Imported source manifest](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/evidence/standalone_sources.json) | Byte-preserved Lean modules, Rust producer and exact arithmetic, fixture, and license texts, with upstream paths and revision. The local Lake target and the two Cargo crate roots assemble those modules in their original namespaces. The local manifests select only the live Regge producer. |
| [GR002](lean4/GR002.lean), [Python domain](code/python/domain), and [application code](code/python/application) | Theorem, model and parity implementations. Section 2.4 names the declarations and Python cases replayed. Existing package services and CLIs have a module guide (`code/README.md`, not in the current tree). |
| [Null-cone comparison](docs/1_README.md) | Chandrasekaran’s original paper, the separate dissection, numerical checks and finite audit. The standalone Lean check elaborates the existing audit file directly. The [Rust companion](code/rust/README.md) retains the reviewers’ native calculations and adds the two-form test in §9.3. |
| Reviewer notebook (`jupyter_notebooks/reviewer_constraint_closure_l1.ipynb`, not in the current tree), speculative models (`speculative/llm.txt`, not in the current tree), and [source triage](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/SOURCE_TRIAGE_2026-11-28.md) | Reviewer demonstrations, historical model families and prior cross-repository audit, respectively. Earlier plans, experiments, and external Rust parity reports retain their dispositions in §4. |

### Edition fingerprints

- SHA-256 of the standalone companion `paper.md`: `86e26c9754898c59731be0a638cdb53d7474682d217f2404e20c4c2b9ec7b4a1`.
- SHA-256 of the standalone source manifest: `e0189f8d131ab2cdfe059babeb7a955b8efea373958317291f360cd83cbb1a5b`.
- SHA-256 of the original supplied manuscript: `676e4ece2df2e5781e22a5cf79916b5e9cb05c61d5b68d21a016ebe3bf71544b`.
- SHA-256 of the complete Python program below, including its final newline: `85aea99d27561901ed64545e9d7623e9bf2da671ba3dcf119f895ea89a5ad5e7`.
- Hashes identify the reviewed edition; they are not proof certificates.


## 8. Complete finite replay

```python
"""Finite checks for paper.md. Python standard library only.

Exact arithmetic checks use Fraction. The final dihedral comparison is
explicitly floating point and is not the proof of the analytic family.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from functools import reduce
from math import acos, sqrt, pi, gcd
import json
import platform


def mat(rows):
    return [[Q(v) for v in row] for row in rows]


def eye(n):
    return mat([[int(i == j) for j in range(n)] for i in range(n)])


def tr(A):
    return [list(row) for row in zip(*A)]


def mm(A, B):
    return [[sum(x * y for x, y in zip(row, col))
             for col in tr(B)] for row in A]


def add(A, B):
    return [[x + y for x, y in zip(a, b)] for a, b in zip(A, B)]


def scale(c, A):
    return [[c * x for x in row] for row in A]


def rank(A):
    A = mat(A)
    r = 0
    for j in range(len(A[0])):
        p = next((i for i in range(r, len(A)) if A[i][j]), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        pivot = A[r][j]
        A[r] = [x / pivot for x in A[r]]
        for i in range(len(A)):
            if i != r:
                c = A[i][j]
                A[i] = [x - c * y for x, y in zip(A[i], A[r])]
        r += 1
        if r == len(A):
            break
    return r


def det(A):
    A = mat(A)
    value = Q(1)
    for j in range(len(A)):
        p = next((i for i in range(j, len(A)) if A[i][j]), None)
        if p is None:
            return Q(0)
        if p != j:
            A[j], A[p] = A[p], A[j]
            value = -value
        pivot = A[j][j]
        value *= pivot
        for i in range(j + 1, len(A)):
            c = A[i][j] / pivot
            A[i] = [x - c * y for x, y in zip(A[i], A[j])]
    return value


def inv(A):
    n = len(A)
    A = [row + unit for row, unit in zip(mat(A), eye(n))]
    for j in range(n):
        p = next(i for i in range(j, n) if A[i][j])
        A[j], A[p] = A[p], A[j]
        pivot = A[j][j]
        A[j] = [x / pivot for x in A[j]]
        for i in range(n):
            if i != j:
                c = A[i][j]
                A[i] = [x - c * y for x, y in zip(A[i], A[j])]
    return [row[n:] for row in A]


def kron(A, B):
    return [[a * b for a in row_a for b in row_b]
            for row_a in A for row_b in B]


def mpow(A, n):
    result = eye(len(A))
    for _ in range(n):
        result = mm(result, A)
    return result


checks = {}
D = mat([[-1, 1, 0], [0, -1, 1], [1, 0, -1]])
E = mat([[1, 1, 1]])
triangle_cases = 0
for w0 in product(range(-2, 3), repeat=3):
    w = list(map(Q, w0))
    total = sum(w)
    for weights in ((1, 1, 1), (1, 2, 3), (3, 1, 2)):
        j = min(range(3), key=lambda k: weights[k])
        r = [Q(0)] * 3
        r[j] = total
        v = [x - y for x, y in zip(w, r)]
        alpha = mat([[0], [v[0]], [v[0] + v[1]]])
        assert [row[0] for row in mm(D, alpha)] == v
        sign = (total > 0) - (total < 0)
        dual = [Q(min(weights) * sign)] * 3
        assert mm(tr(D), [[x] for x in dual]) == mat([[0], [0], [0]])
        assert all(abs(x) <= a for x, a in zip(dual, weights))
        cost = sum(a * abs(x) for a, x in zip(weights, r))
        assert cost == sum(x * y for x, y in zip(dual, w))
        assert cost == min(weights) * abs(total)
        triangle_cases += 1
checks['triangle_primal_dual_cases'] = triangle_cases
assert Q(1, 3) * (1 + 2 + 3) == 2

J3 = mat([[1] * 3 for _ in range(3)])
H = mm(D, tr(D))
assert mm(E, D) == mat([[0, 0, 0]])
assert H == add(scale(3, eye(3)), scale(-1, J3))
assert add(H, mm(tr(E), E)) == scale(3, eye(3))
for vec, eig in (([1, 1, 1], 0), ([1, -1, 0], 3), ([1, 0, -1], 3)):
    assert mm(H, [[Q(x)] for x in vec]) == [[Q(eig * x)] for x in vec]
assert rank(D) == 2 and rank(E) == 1
checks['triangle_topology_and_laplacian'] = 'exact'

# A loss account can change while the raw coordinates remain identical.
source, middle, target = Q(6), Q(3), Q(3, 2)
assert source - target == (source - middle) + (middle - target)
assert Q(1) > 0 and abs(Q(1) - Q(1)) == 0
checks['transport_controls'] = 'reweighting telescopes; enlarged image kills 1'

L = mat([[1] + [int(j // 2 == i) for j in range(10)] for i in range(5)])
LL = mm(L, tr(L))
assert LL == add(scale(2, eye(5)), mat([[1] * 5 for _ in range(5)]))
ones = mat([[1]] * 5)
common = add(ones, scale(-Q(1, 3), mm(LL, ones)))
assert sum(abs(v[0]) for v in common) == Q(20, 3)
assert add(ones, scale(-Q(1, 7), mm(LL, ones))) == mat([[0]] * 5)
private = mat([[1], [0], [0], [0], [0]])
for step in (Q(1, 10), Q(1, 7), Q(1, 3), Q(1)):
    out = add(private, scale(-step, mm(LL, private)))
    assert out == [[1 - 3 * step]] + [[-step]] * 4
    assert sum(abs(row[0]) for row in out) > 1
checks['coexact_fan'] = 'exact Gram; 5 -> 20/3; 4 private-edge step controls'

R = mat([[Q(3, 5), -Q(4, 5)], [Q(4, 5), Q(3, 5)]])
T = mat([[Q(4, 5), -Q(3, 5)], [Q(3, 5), Q(4, 5)]])
quarter = mat([[0, -1], [1, 0]])
triple = mm(mm(R, T), quarter)
assert triple == scale(-1, eye(2))
assert mpow(triple, 2) == eye(2)
assert mpow(quarter, 6) == scale(-1, eye(2))
generic = mpow(R, 6)
assert generic != inv(generic)
for s in (Q(4, 5), Q(2, 5), Q(2)):
    c = 1 - s / 2
    assert 1 - c * c > 0
checks['sector_returns'] = 'exact identity, half-turn, and orientation control'

eta = mat([[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]])
boost = mat([[2, 0, 0, 0], [0, 1, 0, 0], [0, 0, Q(1, 2), 0], [0, 0, 0, 1]])
N = mat([[0, -1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 0], [0, 0, 0, 0]])
assert add(mm(tr(N), eta), mm(eta, N)) == mat([[0] * 4 for _ in range(4)])
assert mm(mm(tr(boost), eta), boost) == eta
assert mm(mm(boost, N), inv(boost)) == scale(2, N)
checks['lorentz_scaling_witness'] = 'exact'

A = mat([[1, 0, 1], [0, 1, 1], [0, 0, 0]])
B = mat([[2, 2, 0], [1, 1, 0], [0, 1, 2]])
P = mat([[1, 0, 0], [0, 1, 0], [0, 0, 0]])
assert mm(P, P) == P == tr(P)
assert mm(P, A) == A and rank(P) == rank(A) == 2
S = mm(mm(tr(B), add(eye(3), scale(-1, P))), B)
assert S == mat([[0, 0, 0], [0, 1, 2], [0, 2, 4]])
joint = [a + b for a, b in zip(A, B)]
assert rank(joint) == rank(A) + rank(S) == 3
checks['boundary_gram_residual'] = 'exact rank 1; combined rank 3'

d = mat([[0, 0], [1, 0]])
parity = mat([[1, 0], [0, -1]])
graded = add(kron(d, eye(2)), kron(parity, d))
unsigned = add(kron(d, eye(2)), kron(eye(2), d))
zero4 = mat([[0] * 4 for _ in range(4)])
assert mm(graded, graded) == zero4
assert mm(unsigned, unsigned) == scale(2, kron(d, d)) != zero4
checks['graded_tensor_sign'] = 'exact'

# Pairs represent a + i*b*sqrt(3), so this is exact algebra, not trig numerics.
def cmul(p, q):
    a, b = p
    c, d0 = q
    return a * c - 3 * b * d0, a * d0 + b * c

z = (Q(-1, 2), Q(1, 2))
assert cmul(cmul(z, z), z) == (Q(1), Q(0))
assert 1 + 1 + 1 != 0
checks['fixed_phase_counterexample'] = 'exact cube-root closure, charge sum 3'

AA = mat([[2, 0], [1, 2]])
BB = mat([[2, 0], [0, 2]])
invariants = []
for C in (AA, BB):
    first = reduce(gcd, (abs(int(x)) for row in C for x in row))
    invariants.append((first, int(abs(det(C))) // first))
assert invariants == [(1, 4), (2, 2)]
checks['integer_extension_data'] = 'Smith invariants (1,4) and (2,2)'

# Check inverse-Gram angle expressions at three rational metrics.
for x in (Q(1), Q(121, 100), Q(2)):
    G = mat([[x, x/2, x/2, x/2], [x/2, 1, Q(1,2), Q(1,2)],
             [x/2, Q(1,2), 1, Q(1,2)], [x/2, Q(1,2), Q(1,2), 1]])
    assert all(det([row[:k] for row in G[:k]]) > 0 for k in range(1, 5))
    assert det(G) == x * (8 - 3*x) / 16
    Gi = inv(G)
    cosB2 = Gi[0][3] ** 2 / (Gi[0][0] * Gi[3][3])
    assert cosB2 == x / (8 * (3 - x)) and Gi[0][3] < 0
    row_sum = sum(Gi[0])
    all_sum = sum(map(sum, Gi))
    assert row_sum ** 2 / (all_sum * Gi[0][0]) == ((4 - 3*x)/4) ** 2
    assert ((row_sum > 0) - (row_sum < 0)) == ((4-3*x > 0) - (4-3*x < 0))
checks['regge_inverse_gram_controls'] = '3 rational metrics; exact signs and cosines squared'

# Independent floating reconstruction from all simplices and hinge incidences.
def squared(u, v, x):
    if u == v:
        return Q(0)
    return x if {u, v} == {0, 1} else Q(1)


def hinge_angle(simplex, hinge, x):
    o, *vertices = simplex
    G = [[(squared(o, u, x) + squared(o, v, x) - squared(u, v, x))/2
          for v in vertices] for u in vertices]
    Gi = inv(G)
    normals = [[Q(0)] * 5 for _ in range(5)]
    normals[0][0] = sum(map(sum, Gi))
    for i in range(4):
        normals[0][i+1] = normals[i+1][0] = -sum(Gi[i])
        for j in range(4):
            normals[i+1][j+1] = Gi[i][j]
    p, q = [i for i, v in enumerate(simplex) if v not in hinge]
    c = -float(normals[p][q]) / sqrt(float(normals[p][p] * normals[q][q]))
    return acos(max(-1.0, min(1.0, c)))


x = Q(121, 100)
simplices = list(combinations(range(6), 5))
deficits = {}
for hinge in combinations(range(6), 3):
    cofaces = [s for s in simplices if set(hinge) <= set(s)]
    assert len(cofaces) == 3
    deficits[hinge] = 2*pi - sum(hinge_angle(s, hinge, x) for s in cofaces)
tetra = (0, 2, 3, 4)
scalar = sum((-1)**j * deficits[tetra[:j] + tetra[j+1:]] for j in range(4))
xf = float(x)
formula = 2*acos(sqrt(xf/(8*(3-xf)))) - acos((4-3*xf)/4) - acos(0.25)
assert abs(scalar-formula) < 1e-12 and scalar < 0
numeric = {'scalar_deficit_coboundary': scalar,
           'analytic_formula_float': formula,
           'absolute_difference': abs(scalar-formula)}
print(json.dumps({'python': platform.python_version(),
                  'exact_check_groups': len(checks),
                  'checks': checks, 'floating_crosscheck': numeric}, indent=2))
```

## 9. Final disposition

The active mathematical object is a finite datum modulo declared repairs, together with a witness that survives those repairs and a specified observable to preserve across extensions. The main paper proves the statements listed in §2 at that scope. The historical high-energy and cosmological claims have explicit dispositions in §4. The next physical and computational constructions have explicit completion criteria in §5. Neither a renamed variable, a solver's success flag, nor a change of representation silently promotes one category into another.

## 10. Sourced PO-035 rows

<a id="10-sourced-po-035-rows"></a>

These four rows are the master ledger of Jeremy H. Carroll, PO-035, package [`090_zero_container_relational_spacetime_and_witness_holonomy`](https://github.com/dbccpage/omega_codex/tree/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/090_zero_container_relational_spacetime_and_witness_holonomy). The reader’s account is the [sourced note](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/ideas/po035_zero_container_relational_spacetime.md). They are not claims P01–P29. Each row keeps claim status `REQUIRES_CORRECTION`. R02-RELATIONAL-SPINE keeps proof status `FORMAL SPECIFICATION`. The source manuscript’s §9 status column is not the authority for this table. A Python count in the source package is not the status of a row. The monograph’s finite repair results stay on the supplied terms of Definition 1. Ambient continuum general relativity, exact \(\partial_\mu J^\mu=0\), and a unique relational Regge curvature are not added to §2 by this table. Emergence of GR, of Lorentz invariance, and of dynamical halting remains **OPEN**; all four rows remain `REQUIRES_CORRECTION` and no finite mechanism in §11 promotes any of them. The R03 quotient expression below is ill-typed as written (correction in paper §12.4.1) and is kept only as the historical source statement; the R04 certificate is a validity check on supplied data, not a discovery procedure and not a halting dynamics.

| Claim ID | Statement kept from the source master row | Claim status | Proof status | Open obligations beside the claim |
|---|---|---|---|---|
| **R01-EMERGENT-CAUSALITY** | Under continuum carrier refinement \(a\to 0\), the Lieb–Robinson Duhamel influence envelope converges to the sharp Minkowski forward causal cone with \(c_{\mathrm{eff}}=v_{\mathrm{LR}}\), and the discrete defect 4-current satisfies \(\partial_\mu J^\mu=\mathcal{O}(a^2)\to 0\). | REQUIRES_CORRECTION | WRITTEN PROOF | OBL-R01-01 metric scale/dilation non-invariance. OBL-R01-02 continuum scaling gap. OBL-R01-03 null-boundary prefactor. OBL-R01-04 non-manufactured current conservation. Verbatim source cell: Open obligations OBL-R01-01..04: metric scale/dilation non-invariance, continuum scaling gap, null-boundary prefactor, and non-manufactured current conservation (review findings F1, F5). |
| **R02-RELATIONAL-SPINE** | Formal operational definition of the 8-stage vocabulary Presentation \(\to\) Family \(\to\) Representation \(\to\) Fiber Bundle \(\to\) Fact \(\to\) Compression \(\to\) Obstruction \(\to\) Relational Regge Curvature, grounding relational difference cochains without ambient containers. | REQUIRES_CORRECTION | FORMAL SPECIFICATION | OBL-R02-01 identity transport zero control. OBL-R02-02 cross-fiber transport/covariant coboundary. OBL-R02-03 categorical functoriality. Verbatim source cell: Open obligations OBL-R02-01..03: identity transport zero control, cross-fiber transport/covariant coboundary, and categorical functoriality (review finding F4). |
| **R03-REGGE-HOLONOMY** | Regge deficit \(\epsilon_h=2\pi-\sum\theta\) on codimension-2 bones is identical to irreducible cochain quotient holonomy without an ambient metric container, and \(d^1\circ d^0\equiv 0\). **[Correction (OBL-R03-02): the original display was ill-typed — \(d^1\delta\in C^2\) while \(\operatorname{im}(d^0)\subseteq C^1\), so the curvature cannot be reduced modulo \(\operatorname{im}(d^0)\). Correct objects: repair quotient \(C^1/\operatorname{im}(d^0)\), curvature \(d^1\delta\in C^2\), induced map \(\overline{d^1}:C^1/\operatorname{im}(d^0)\to C^2\) with \(\ker\overline{d^1}=\ker(d^1)/\operatorname{im}(d^0)=H^1\) and \(\operatorname{im}\overline{d^1}=\operatorname{im}(d^1)\) (paper §12.4.1, P05). The historical expression survives only in the archival copies under `docs/historical/090_po035/`, marked as requiring correction.]** The sourced note also records the open gap: on the exact hexagonal star with center \(0\) and outer values \(1,2,3,4,5,6\), the printed signed cosine law returns deficit \(2\pi\), and \(d^1\circ d^0=0\) does not identify \(\epsilon_h\) with \(d^1\delta\). | REQUIRES_CORRECTION | WRITTEN PROOF | OBL-R03-01 decouple additive cochain curvature from metric Regge deficit. OBL-R03-02 correct quotient space type errors. OBL-R03-03 formulate geometric bridge conditions. Verbatim source cell: Open obligations OBL-R03-01..03: decouple additive cochain curvature from metric Regge deficit, correct quotient space type errors, and formulate geometric bridge conditions (review finding F2). |
| **R04-OPERATIONAL-STICKINESS** | Projection friction \(\inf_\alpha\|\delta-d^0\alpha\|_1>0\) halts fluent continuation when a difference cochain cannot factor through local gauge repair, certified by a dual witness \(y\in\ker((d^0)^T)\) with \(\|y\|_\infty\le 1\) and \(y^T\delta>0\). **[Scope: exact checking validates a supplied witness/repair pair; it does not discover the witness, the repair, or the optimum, and it establishes no halting dynamics (OPEN).]** | REQUIRES_CORRECTION | WRITTEN PROOF | OBL-R04-01 remediate floating LP false zeros via exact dual certificates. OBL-R04-02 distinguish gauge friction from dynamical halting. OBL-R04-03 provide operational measurement model. Verbatim source cell: Open obligations OBL-R04-01..03: remediate floating LP false zeros via exact dual certificates, distinguish gauge friction from dynamical halting, and provide operational measurement model (review findings F3, F6). |

## 11. GR090 integration mechanism rows (Slice B)

These rows record the finite mechanisms mechanized for the GR090
integration (paper §12.4). Status **CHECKED** here means: Lean
declarations kernel-checked from the staged tree with the pinned
v4.33.0 core-only toolchain, and/or exact `Fraction` Python tests
executed from the staged tree (verification record:
`docs/gr090_source_crosswalk.md` §Verification). It does not upgrade
any P01–P29 row, close any O01–O08 obligation, or promote PO-035
R01–R04 out of `REQUIRES_CORRECTION` (§10, unchanged). No row derives
general relativity, Lorentz invariance, a continuum limit, or a
dynamical halting; GR emergence, Lorentz emergence, and halting
remain **OPEN**, and R01–R04 remain `REQUIRES_CORRECTION`.
Ownership: these are finite instances beside the estate's canonical
owners (`GR002.SimplicialComplex`, `GR002.QuotientL1Duality`,
`GR002.StrongLPDuality`, `WitnessedDifference.NonabelianCurvatureShadow`;
Python `code/python/domain/cochain/`), importing none of them and
imported by none; no new framework, shim, or moved declaration.
Aleph-side equivalents exist independently and DDA equivalents were
not verified from a local mirror in this repair — no cross-estate
identification or compatibility is asserted (crosswalk fence).
**AuthorityEffect: None.**

| ID | Mechanism and holds-on terms | Exact evidence | Boundary / does not establish |
|---|---|---|---|
| GR090-M1 | Additive cochain curvature and gauge-invariant holonomy on the oriented triangle, exact `Rat`: \(d^1\circ d^0=0\); exact iff zero holonomy; curvature descends to \(C^1/\operatorname{im}(d^0)\) with \(\ker\overline{d^1}=H^1\) trivial there. Negative control: unfilled 4-edge cycle (\(C^2=0\), \(d^1=0\)) where \(\delta=(1,0,0,0)\) is flat but not exact and \(\ker\overline{d^1}=H^1=C^1/\operatorname{im}(d^0)\) is nontrivial; exact \(\Rightarrow\) flat on both. Holds on the declared triangle/cycle incidences only. | Lean `GR090.CochainHolonomy.d1_d0_zero`, `GR090.CochainHolonomy.holonomy_gauge_invariant`, `GR090.CochainHolonomy.exact_holonomy_zero`, `GR090.CochainHolonomy.zero_holonomy_exact`, `GR090.CochainHolonomy.curvatureBar_eq_zero_iff`, `GR090.CochainHolonomy.curvatureBarCycle_eq_zero`, `GR090.CochainHolonomy.exact_isFlatCycle`, `GR090.CochainHolonomy.flat_not_exact_unfilled_cycle`, `GR090.CochainHolonomy.cycleWitness_class_ne_zero`; Python `test_flat_not_exact_unfilled_four_cycle`, `test_d1_d0_zero_exhaustive_small`, `test_cycle_holonomy_gauge_invariant_random`, `test_exact_iff_residuals_vanish`, `test_nonabelian_holonomy_conjugates_under_gauge` (permutation transports). | General-complex / cross-fiber transport (OBL-R02-02) and categorical functoriality (OBL-R02-03) remain open; R02 stays `REQUIRES_CORRECTION`. General hollow/filled \(H^1\) owner is `GR002.SimplicialComplex` (`ring3_h1_nontrivial`, `tri3_h1_trivial`); the cycle instance is beside it, not a second framework. Flatness on the unfilled cycle is vacuous (\(C^2=0\)); no metric/Regge identification follows (R03 unchanged). Nonabelian Python check is a **finite instance only**: one seeded triple of permutation transports in \(S_4\) (`random.Random(35)`) plus the flat identity loop; it proves no universal nonabelian gauge statement and is not geometric transport (O02). General Lean owner: `WitnessedDifference.NonabelianCurvatureShadow` (`walkBij_gauge_covariant`, `walkBij_closed_loop_conjugacy`); GR090 is a regression instance beside it, not a second framework. |
| GR090-M2 | Exact ℓ¹ dual witness on the triangle: \(y\in\ker((d^0)^T)\), \(\|y\|_\infty\le1\) certifies \(y\cdot\delta\le\|\delta-d^0\alpha\|_1\) for all \(\alpha\); exact data bound \(0\). **Exact optimum (theorem claim, unit-weight P04 in coordinates): \(\min_\alpha\sum_e|\delta_e-(d^0\alpha)_e|=|\delta_0+\delta_1+\delta_2|\); for \(\delta=(1,1,1)\) the cost is exactly \(3\) (attained at \(\alpha=0\), certified by \(y=(1,1,1)\)). The earlier \(y=(1/3,1/3,1/3)\) bound \(\ge1\) is valid but not sharp and is not the repair cost.** Certificate *validity* checking only: supplied data are verified/refused exactly; no witness, repair, or optimum is *discovered*, no LP is solved, and existence at generality is P03 / `GR002.StrongLPDuality`, not this instance. | Lean `GR090.CochainHolonomy.ker_d0T_triangle`, `GR090.CochainHolonomy.dual_witness_bound`, `GR090.CochainHolonomy.dual_bound_zero_on_exact`, `GR090.CochainHolonomy.triangle_stickiness_witness`, `GR090.CochainHolonomy.triangle_repair_cost_exact`, `GR090.CochainHolonomy.triangle_ones_repair_cost_three`, `GR090.CochainHolonomy.curvatureBar_bijective`; Python `test_dual_witness_certifies_l1_lower_bound`, triangle-exact and malformed-input adversarial tests (brute-force oracle, invalid certificates refused). | Supplies the finite exact-certificate pattern behind OBL-R04-01 at triangle scope only. Operational stickiness/halting (OBL-R04-02/03) unproved; R04 stays `REQUIRES_CORRECTION`. General duality remains P03 (manuscript + imported LP duality). |
| GR090-M3 | Regge deficit bookkeeping from declared angles, exact coefficients of \(\pi\); closed-surface counting \(\sum\mathrm{deficit}=2\chi\) from face-angle sum and \(3F=2E\); tetra/octa/icosa totals \(4\); decoupling witness curvature \(1\ne\) deficit \(0\). No geometric realizability asserted. | Lean `GR090.ReggeGaussBonnet.flat_vertex_deficit_zero`, `GR090.ReggeGaussBonnet.six_equilateral_flat`, `GR090.ReggeGaussBonnet.total_deficit_eq`, `GR090.ReggeGaussBonnet.gauss_bonnet_counting`, `GR090.ReggeGaussBonnet.tetrahedron_total`, `GR090.ReggeGaussBonnet.octahedron_total`, `GR090.ReggeGaussBonnet.icosahedron_total`, `GR090.ReggeGaussBonnet.curvature_deficit_decoupled`; Python `test_regge_deficit_decoupled_from_cochain_curvature`. | Refutes identifying the two quantities without extra hypotheses; does not supply those hypotheses (OBL-R03-01/03), correct the signed cosine law (OBL-R03-02), or prove any Regge dynamics. R03 stays `REQUIRES_CORRECTION`; P19–P21 unchanged. |
| GR090-M4 | ℓ¹ causal lattice on \(\mathbb Z^2\): partial order, positive dilation preserves causality, finite propagation neighbourhood. Diamond: Lean proves the **recurrence arithmetic** of the defined `diamondCount n = 2n^2+2n+1` (step adds \(4(n+1)\)) and ratio bounds for all \(n\); Lean does **not** prove `diamondCount` equals the enumerated cardinality \(\#\{(t,x):|t|+|x|\le n\}\). Python brute-force enumeration agrees with the formula for \(n=0,\dots,8\) only. Recurrence \(\ne\) enumeration theorem \(\ne\) scaling limit. | Lean `GR090.L1CausalLattice.causal_refl`, `GR090.L1CausalLattice.causal_antisymm`, `GR090.L1CausalLattice.causal_trans`, `GR090.L1CausalLattice.dilate_preserves`, `GR090.L1CausalLattice.diamondCount_succ`, `GR090.L1CausalLattice.diamond_ratio_bounds`; Python `test_l1_causal_lattice_scaling_and_propagation`. | Counting/order facts only. No continuum limit, Lorentz emergence, velocity scaling, or current conservation: OBL-R01-01…04 and O04 remain open; R01 stays `REQUIRES_CORRECTION`; P26/P27 unchanged. |
| GR090-M5 | Finite constraint-algebra closure: antisymmetry ⇒ self-bracket \(0\); closure under linear combinations given bilinearity and a subspace-closed target; Dirac parity **instances only**: Lean dimension 1 (`dirac_1x1_singular`: antisymmetric entry \(=0\)) and dimension 3 (`dirac_3x3_det_zero`: written-out determinant expression \(=0\)); no general odd-dimensional antisymmetric-singularity theorem is proved in Lean. Python checks seeded exact determinant-\(0\) instances in dimensions \(1,3,5\) — finite checking, not the general theorem. Antisymmetric non-Jacobi witness. | Lean `GR090.ConstraintClosure.self_bracket_zero_of_antisymm`, `GR090.ConstraintClosure.closure_under_combination`, `GR090.ConstraintClosure.dirac_1x1_singular`, `GR090.ConstraintClosure.dirac_3x3_det_zero`, `GR090.ConstraintClosure.dirac_pair_invertible`, `GR090.ConstraintClosure.antisymm_not_jacobi_witness`; Python `test_constraint_closure_examples_and_counterexample`, `test_dirac_matrix_parity`. | Class-A salvage content only. No ℓ¹ structure of physical law, no ADM/Wheeler–DeWitt algebra claim, no SM/SUSY inference (quarantined material stays quarantined). |
| GR090-M6 | Graded vs unsigned tensor sign, **specific coefficient only**: in the two-step tensor square, the \(e_1\otimes e_1\) coefficient of \(D^2(e_0\otimes e_0)\) for \(D=d\otimes I+s\,I\otimes d\) is \(1+s\): \(0\) graded (\(s=-1\)), \(2\ne0\) unsigned (\(s=+1\)), characteristic zero. No general tensor-product nilpotency \(D^2=0\) is mechanized here (manuscript P29 scope). | Lean `GR090.TensorSign.graded_d_squared_zero`, `GR090.TensorSign.unsigned_d_squared_two`, `GR090.TensorSign.unsigned_not_nilpotent`; Python `test_tensor_sign_graded_vs_unsigned`. | Finite sign control beside P29 only; no spectral-sequence convergence beyond IMPORTED P09, no monoidal/SUSY claim. |

Lean total: **68 theorems** (45 + 8 + 6 + 6 + 3 by namespace;
finite carriers typed `Fin 3 → Rat` / `Fin 4 → Rat`, with the legacy
`Nat → Rat` encoding retained only as a labelled regression
(`legacy_holonomy_zero_not_exact`,
`legacy_restriction_not_injective`: zero declared holonomy does not
imply exactness on `Nat → Rat`, restriction to `Fin 3` is not
injective). `GR090.AxiomAudit` prints axioms for all **101
declarations** (68 theorems + 32 defs/abbrevs + 1 structure) and
proves nothing itself; standard axioms only, no `sorryAx`.
Census reconciliation: the earlier 61 was 64 − 3 exact-sequence
theorems (`exact_sequence_pointed`, `triangle_exact_sequence`,
`cycle_exact_sequence`); 64 was the pre-repair theorem total; the
earlier 72 audit prints were 64 theorems + 8 defs, not 72 theorems. Python total: **29 exact tests** (23 prior + simplicial-vs-directed, orientation reversal, two-edge cycle, compound vertex aliasing, primal-dual headline delta=y=(1,1,1) alpha=0 cost 3, explicit-check guard; runner exits nonzero under python -O on failure) (`test_d1_d0_zero_exhaustive_small`, `test_cycle_holonomy_gauge_invariant_random`, `test_exact_iff_residuals_vanish`, `test_dual_witness_certifies_l1_lower_bound`, `test_nonabelian_holonomy_conjugates_under_gauge`, `test_regge_deficit_decoupled_from_cochain_curvature`, `test_l1_causal_lattice_scaling_and_propagation`, `test_constraint_closure_examples_and_counterexample`, `test_dirac_matrix_parity`, `test_tensor_sign_graded_vs_unsigned`, `test_flat_not_exact_unfilled_four_cycle`).
`lean4/GR090.lean` is an aggregate root importing the five mechanism
modules; it is not a forwarding shim for a moved module, and no
existing module is rewired or renamed by this integration.

### 11.1 Distinctions (consolidated in paper §12.4.2)

Paper §12.4.2 is the single consolidated statement of six
distinctions governing every §11 row; no §11 status crosses them:
(a) quotient obstruction \(\Phi_K(\omega)=\inf_\alpha\|\omega-d_0\alpha\|_1\)
vs cohomological obstruction (\(H^1\) class, flat-not-exact;
P05 PROVED, triangle/cycle instances CHECKED); (b) extension vs
repair — faithful cellular inclusion, unchanged positive weights,
\(\Phi_K(i^*\omega')\le\Phi_{K'}(\omega')\) (P06/P07 PROVED in
manuscript, not Lean-checked; extension can change \(H^1\) without
eliminating \(\Phi_K\)); (c) additive curvature vs nonabelian
holonomy (Python finite instance only; general owner
`WitnessedDifference.NonabelianCurvatureShadow`); (d) holonomy vs
metric Regge deficit (decoupling witness CHECKED; identification
R03 `REQUIRES_CORRECTION`, OPEN); (e) finite \(\ell^1\) causal
partial order/dilation vs Lorentz invariance (order CHECKED;
Lorentz R01 `REQUIRES_CORRECTION`, OPEN); (f) static dual
certificates vs dynamical termination/halting (validity CHECKED;
halting R04 `REQUIRES_CORRECTION`, OPEN).

## 12. GR090 source crosswalk (summary)

The complete per-file crosswalk — all 225 fetched source files, each
classified **integrated**, **docs**, or **unported**, with blob SHA,
staged destination where any, and deletion disposition — is
`docs/gr090_source_crosswalk.md`; the historical/process rationale is
`docs/gr090_historical_process_disposition.md`, and byte-identical
archival copies of the twelve papers, the PO-035 prose/ledger/license
files, and the three earlier ledgers are under `docs/historical/`.
Summary counts are recorded there and in §13; unported files are
untouched in place, neither endorsed nor deleted. Archive receipt
(this repair): the 22 archival copies under `docs/historical/` named
in the crosswalk recompute locally to exactly their crosswalk git
blob SHA-1s and byte counts (22/22 match, none missing;
`docs/historical/README.md` is not itself an archival copy). The
archived PO-035 `SHA256SUMS` manifest does **not** verify the
archived tree: it mismatches the archived `README.md`,
`claim_ledger.md`, and manuscript, and lists 12 files absent from
the archive (the 11 unported code/tests/scripts/config rows, plus a
`.gitignore` with no crosswalk row); it is stale/incomplete
historical provenance, not a deposit-custody receipt, and no deletion rests on it.
The separate new manifest
`docs/gr090_relocated_archival_sha256sums.txt` (paths relative to
`docs/historical/`) certifies only the current staged archival
bytes; it does not repair the original manifest (3 valid /
3 mismatch / 12 absent), does not certify deposit custody, and
changes no deletion eligibility (A15+B7+C6+D1 unchanged, execution
Jeremy's; 197 unported retained; deletion RED, nothing deleted).

## 13. Deletion disposition (Jeremy's later decision; nothing deleted here)

No deletion is staged by this integration, and no shim is created.
Candidates below require Jeremy's explicit word, in this order of
safety (exact per-file manifest, categories A–F with archival
SHA-256s: `docs/gr090_deletion_manifest.md`):

1. **Original paths of the twelve papers** (§12.3 of the paper) and
   **the three earlier claim ledgers**
   (`big_bang_and_the_gtoc_universe_claim_ledger.md`,
   `constraint_closure_and_the_l1structure_of_physical_law_claim_ledger.md`,
   `constraint_closure_l1_toy_model_claim_ledger.md`): archival copies
   are staged under `docs/historical/`; delete originals only after
   confirming no live inbound links depend on the root paths.
2. **`llm.txt`**: derived machine index, unported; delete or
   regenerate from the integrated paper/ledger, do not hand-maintain.
3. **Six pre-existing Lean forwarding shims**
   `lean4/{HodgeDiracSUSY,HodgeSplitC3,LinearEnergy,PonzanoRegge6j,ReggeDeficit,TopDimensionVanishing}.lean`:
   delete only after rewiring importers (including lakefile
   defaultTargets/libs and any external importers) to the canonical
   `GR002.*` owners. This slice does not rewire them.
4. **PO-035 folder**
   `090_zero_container_relational_spacetime_and_witness_holonomy/`:
   prose/ledger/license archival copies are staged under
   `docs/historical/090_po035/`, but the float code, tests, scripts,
   `pyproject.toml`, and `verify_deposit.py` are **unported**, not
   replaced. Delete the folder only as a whole, after a separate
   decision on that code and on deposit custody (`SHA256SUMS`,
   `release_identity.json`); do not delete its LICENSE/README while
   its code remains.

Retain in place: `paper.md`, `paper_claim_ledger.md`, `README.md`
(update its map separately), `.gitignore`, `docs/null_cone_*.md`,
`code/python/` and `lean4/` estates (except item 3), and all unported
files not named above. Duplicate-owner questions flagged in the
crosswalk (root vs domain `quantum_presheaf.py`, three LP/dual owners,
two rational-field Lean owners) are separate censuses, not settled
here.


## Cross-paper evidence on the original terms

Read the [integrated section](paper.md#two-ships-and-the-limits-of-reconstruction), the [Two Ships crosswalk](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/docs/two_ships/consolidation_crosswalk.md) and the [finite QM and computing replay](../ANA-300-TFQM/docs/aleph_physics.md). This supplement keeps the numbered edition unchanged.

| Source IDs | Terms and result | Evidence and limit |
|---|---|---|
| [A-01–30 and OP series](paper_claim_ledger.md#14-two-ships-rows) | Closed additive walks cancel origin shifts. A full-support Bell table can lack a positive global extension. | Finite Lean instances and paper countermodels. Metric reconstruction and backreaction remain open. |
| [TS and IR](https://github.com/dbccpage/omega_codex/blob/ef9bfca486b25bd94d12c1586eabdc4cde806cf0/atlas/ANA-300-TFQM/docs/ir/review.md) | Exact independent Q8 comparison with all partners and identity control requires at least eight messages per side. | Lean lower bound and finite Python replay. Restricted partners change the bound. |
| [DYN and HJ](https://github.com/dbccpage/omega_codex/blob/ef9bfca486b25bd94d12c1586eabdc4cde806cf0/atlas/ANA-300-TFQM/docs/dynamics/paper_claim_ledger.md) | Equal endpoints can lose quadratic cost. The recurrence uses supplied costs and attained optima. | Finite identities and executable controls. No derivation of the action or smooth limit. |
| QC families (`../007_quantum_computing/paper_claim_ledger.md`, not in the current tree) | Gate, terminal pairs and miss-only recursion have separate resource terms. | Three Lean modules and finite replay. Missing witnesses retain the original refusals. |
| [TS-V-01–12](paper_claim_ledger.md#14-two-ships-rows) | Twin films and a joined Bell table on one reunion: tick-cochain period `−(k−1)²j`, frame closure on every loop, no area law, table blind to aging under a fixed trial-ID join, rational quantum realization of `η = 3/5`. | Lean `fm/lean/Aleph/TwoShipsVideos.lean` (29 theorems, core) and Rust `two_ships_videos` (12 tests). Nothing gravitational forced on these terms; film-only switch reading needs the sampling condition. |
| [TS-C-01–12](paper_claim_ledger.md#14-two-ships-rows) | Two gravitating clocks: reunion scores `±2√2` at half a turn of mixed phase, separable bound `√2` with trusted analyzers, exact static response of linearized 4D Regge, battery null, interaction time. | Lean `fm/lean/Aleph/TwoShipsClocks.lean` (32 theorems, core) and Rust `two_ships` (24 tests). Coherent gravitational response is supplied. No value of `α`; the carrier is not identified. |


## ONE–ALEPH finite-control bridge — claim receipt (new slice)

**Source:** [Aleph.FiniteControlDescent](../../fm/lean/Aleph/FiniteControlDescent.lean), [Aleph.IR.SemanticQuotient](../../fm/lean/Aleph/SemanticQuotient.lean), [cycle period](../../fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean), [relay gauge](../../fm/lean/Aleph/0.4.1.12.6.RelayGauge.lean).

**Terms:** Total deterministic control actions; all finite words in the supplied alphabet; declared indexed readouts; decoders defined on realized report values only. No privileged global clock, metric or coordinate index.

**Claim:** Report fibers preserve all future demanded readouts iff they refine contextual equivalence. One-step report congruence plus readout descent is sufficient but not generally necessary. Additive closed-walk gauge cancellation and nonzero-cycle obstruction are separate finite physical examples, not proofs of Einstein's equations.

**Checks:** The finite-word criterion and Q8/H₂ falsifiers were added in Lean 4.35 Core source; **UNEXECUTED in this integration session**. PR #1582's earlier passing checks refer to different source revisions and do not certify these edits. The existing SR and GR sources were inspected, not rebuilt.

**Open:** SR bearing propagation with explicit admissible transport; full GR holonomy readout, metric reconstruction, curvature coupling and backreaction; exact preservation of paper-to-Aleph public interfaces after further alias migration. **TOE OPEN.**

**Countermodel:** A forgotten report distinction may reappear after a permitted control: the Q8 rotation report merges opposite signs, and the H₂ magnitude report merges inputs with different post-gate intensity. No universal descent without the named demands.

## 14. Two Ships rows

<a id="14-two-ships-rows"></a>

These rows moved here from `docs/two_ships/paper_claim_ledger.md`. The Two Ships paper is now sections of [papers and derivations](docs/papers_and_derivations.md), and "Two Ships paper §" below means those sections. Status labels are the Two Ships ones: `PROVED`, `CHECKED`, `CONDITIONAL`, `ASSUMED`, `CONJECTURE`, `REFUTED`, `NOT DERIVED`. They are not the §1 vocabulary. **AuthorityEffect:** None.

The Rust checks are in [`ship_claims.rs`](code/rust/tests/ship_claims.rs), [`two_ships_videos.rs`](code/rust/tests/two_ships_videos.rs), [`two_ships_clocks.rs`](code/rust/tests/two_ships_clocks.rs) and [`two_ships_regge.rs`](code/rust/tests/two_ships_regge.rs). The Lean checks are in [`TwoShipsClaims`](../../fm/lean/Aleph/TwoShipsClaims.lean), [`TwoShipsVideos`](../../fm/lean/Aleph/TwoShipsVideos.lean), [`TwoShipsClocks`](../../fm/lean/Aleph/TwoShipsClocks.lean) and [`TwoShipsRegge`](../../fm/lean/Aleph/TwoShipsRegge.lean). The rows A-01 to S6-05 once named a crate and a Lean module that were not in the repository; their check columns now name the replacements. 

### 14.1 Established Core Claims (`A-01`–`A-30` from `paper.md`)

| ID | Claim | Paper Status | Rust / Lean Check |
|---|---|---|---|
| `A-01` | Echo bounds `a ≺ b ≺ a'` and non-privileged local record structure | PROVED as record algebra | Rust `a01_echo_gives_bounds_and_no_instant`; Lean `echo_bounds`, `order_does_not_fix_durations` |
| `A-02` | Archimedean/no-crossing repetition group embeds in `(R, +)` up to unit | CONDITIONAL | Rust `a02_repeats_can_fail_to_reach_a_larger_step`; Lean `repeats_never_reach`, `no_archimedean_mark`, `free_but_not_uniform` |
| `A-03` | Unit invariance of echo product `K` and multiplicativity on relays | PROVED | Rust `a03_echo_product_ignores_units_and_relays_multiply`; Lean `echo_product_unit_free`, `relay_multiplies` |
| `A-04` | Lossless stationary `(R,S,W)` presentation, origin-gauge cycle sums, relay coupling | PROVED within affine model | Rust `a04_op06_s604_origin_shifts_keep_cycle_sums`, `a04_round_trip_and_relay_bound`; Lean `normalized_origin_shift`, `unnormalized_shift_breaks`, `cycleSum3_gauge_invariant`, `cycleSum4_gauge_invariant`, `round_trip_reads_symmetric`, `exp04_relay_bound`, `op06_relay_dominance_gap` |
| `A-05` | Exact bilinear lift `B^(o)` and three-ship determinant factorization | PROVED | Rust `a05_triangle_sign_is_the_signature`; Lean `lift_inverse`, `det_factorization`, `det_positive`, `det_negative`, `det_zero` |
| `A-06` | Degeneracy-safe quadratic signature and hidden-null countermodel (`CM-P-03`) | CHECKED/CONDITIONAL | Rust `a06_two_ships_fit_alone_and_not_together`; Lean `cm_p03_five_ship` |
| `A-07` | Recoverability criterion by reconstruction maps and fiber collisions | PROVED | Rust `a07_a12_a13_forgotten_records_collide` |
| `A-08` | Nonaffine unforced transverse comparison and scalar information loss | CHECKED | Rust `a08_unforced_flyby_has_a_bent_comparison`; Lean `flyby_is_not_affine` |
| `A-09` | Flat inertial quadratic delay law and finite algebraic feasibility test | CONDITIONAL | Rust `a09_delay_readings_are_fitted_or_refused`; Lean `quadratic_third_difference`, `cancel`, `three_samples_fix_quadratic`, `superluminal_record_refused` |
| `A-10` | Correctly paired stationary-point identity | PROVED within model | Rust `a10_paired_emission_identity_from_exact_derivatives`; Lean `paired_emission_contact`, `midpoint_contact`, `stationary_point_values` |
| `A-11` | Conditional `kappa`-transformation family and normalized Lorentz branch | CONDITIONAL | Rust `a11_moves_compose_inside_the_family`; Lean `moves_compose`, `move_keeps_form`, `lines_do_not_force_affine` |
| `A-12` | Indefinite invariant `Q` and invariant-only collision | PROVED/CHECKED | Rust `a07_a12_a13_forgotten_records_collide`; Lean `boost_keeps_product`, `same_interval_different_record` |
| `A-13` | Accumulated histories not fixed by endpoint factors | PROVED by countermodels | Rust `a07_a12_a13_forgotten_records_collide`; Lean `endpoints_do_not_fix_total` |
| `A-14` | Minkowski reconstruction from affine inertia, cones, clocks, global assumptions | CONDITIONAL | Rust `a14_a18_nine_light_rays_leave_one_scale`; Lean `null_rays_fix_form_up_to_scale`, `one_clock_fixes_scale` |
| `A-15` | Rindler flat countermodel and ruler/optical distinction | CHECKED | Rust `a15_accelerated_ships_in_flat_space`; Lean `rindler_round_trip`, `optical_is_not_ruler` |
| `A-16` | Nonnegative second difference for flat inertial squared separation; `(4,4,1) -> -3` | PROVED | Rust `a16_second_difference_rejects_the_tidal_record`; Lean `affine_sq_second_diff`, `exp09_record_refused` |
| `A-17` | Route/loop equivalence exactly for invertible comparisons | PROVED | Rust `a17_routes_are_loops_exactly_for_invertible_maps`; Lean `route_is_loop`, `resets_have_no_loop` |
| `A-18` | Causal → conformal, free fall → projective, EPS → Weyl | CONDITIONAL | Rust `a14_a18_nine_light_rays_leave_one_scale`; Lean `null_rays_fix_form_up_to_scale`, `one_clock_fixes_scale` |
| `A-19` | Clock integrability requires exactness, not merely closedness | CONDITIONAL | Rust `a19_closed_is_not_exact_on_a_ring` |
| `A-20` | CHSH bound `|S| <= 2` and positive-joint obstruction | PROVED | Rust `a20_a21_s601_signed_tables_repair_bell_at_a_price`; Lean `chsh_det_bound`, `score_cons`, `negative_mass_bound`, `no_negative_mass`, `positive_joint_bound`, `squared_amplitudes_do_not_help`, `wins_one_or_three`, `signed_table_exact`, `signed_table_values`, `signed_table_optimal` |
| `A-21` | Exact PR/isotropic signed residuals (`N*(4)=1/2`, `N*(12/5)=1/10`, weights `3/16`, `-1/16`) | PROVED/CHECKED | Rust `a20_a21_s601_signed_tables_repair_bell_at_a_price`; Lean `chsh_det_bound`, `score_cons`, `negative_mass_bound`, `no_negative_mass`, `positive_joint_bound`, `squared_amplitudes_do_not_help`, `wins_one_or_three`, `signed_table_exact`, `signed_table_values`, `signed_table_optimal` |
| `A-22` | Finite and measure-theoretic square-root identities | PROVED | Rust `a22_a23_square_roots_and_layers`; Lean `hellinger`, `root_unique`, `sign_is_lost`, `weights_cannot_cancel`, `plane_interference`, `second_reading_needed`, `fourth_power_fails`, `weight_keeps_polar`, `products_fix_bilinear` |
| `A-23` | Layer-cake `sqrt(d_1)` embedding and failure of ordinary `L^1` Hilbert isometry | PROVED | Rust `a22_a23_square_roots_and_layers` |
| `A-24` | Nonnegative squared-amplitude forgetting cannot repair CHSH | PROVED | Rust `a24_squared_amplitudes_stay_classical`; Lean `chsh_det_bound`, `score_cons`, `negative_mass_bound`, `no_negative_mass`, `positive_joint_bound`, `squared_amplitudes_do_not_help`, `wins_one_or_three`, `signed_table_exact`, `signed_table_values`, `signed_table_optimal` |
| `A-25` | Signed-real and real-plane interference representations | CHECKED within additive model | Rust `a25_a26_interference_and_polarization`; Lean `hellinger`, `root_unique`, `sign_is_lost`, `weights_cannot_cancel`, `plane_interference`, `second_reading_needed`, `fourth_power_fails`, `weight_keeps_polar`, `products_fix_bilinear` |
| `A-26` | Conditional polarization and tensor-product closure (real local-tomography failure) | CONDITIONAL | Rust `a25_a26_interference_and_polarization`, `a26_op08_real_states_that_local_tests_cannot_separate`; Lean `hellinger`, `root_unique`, `sign_is_lost`, `weights_cannot_cancel`, `plane_interference`, `second_reading_needed`, `fourth_power_fails`, `weight_keeps_polar`, `products_fix_bilinear` |
| `A-27` | Independence of unequal histories and Bell infeasibility | CHECKED | Rust `a27_aging_and_bell_failure_vary_separately`; Lean `flat_has_joint`, `strong_has_none`, `aging_and_bell_independent` |
| `A-28` | Microcausal local-algebra model gives no-signaling with Bell compatibility | CONDITIONAL | Rust `a28_a29_exp16_tables_come_from_one_state`; Lean `commuting_ports_do_not_signal`, `exp16_tables_are_quantum` |
| `A-29` | Explicit joint relativistic/quantum realization | CHECKED as model | Rust `a28_a29_exp16_tables_come_from_one_state`; Lean `commuting_ports_do_not_signal`, `exp16_tables_are_quantum` |
| `A-30` | Einstein dynamics, unique QM, and joint backreaction | NOT DERIVED | — |

### 14.2 Integrated Open-Problem Claims (`OP-3.5`, `OP-06`–`OP-10`, Two Ships paper §4)

Source: [docs/nemotron_ultra_op35_op10_receipt.md](https://github.com/dbccpage/omega_codex/blob/f2b27599df4473d6c6a647a05d04f91313774c63/atlas/ANA-200-SR-GR/docs/two_ships/nemotron_ultra_op35_op10_receipt.md) and [the Two Ships paper](docs/papers_and_derivations.md) §4 (audited; LLM prose alone is not treated as proof).

| ID | Claim | Status after Audit | Evidence / Rust & Lean Checks |
|---|---|---|---|
| `OP-3.5` | Bounded `J_Q` and `J_NS` compatibility; PR box separates `J_NS` from `J_Q`; `J_0` and `J_delta` finite tidal-phase exclusions; unrestricted drift blocks backreaction attribution | CLOSED ON BOUNDED / FINITE MODELS; general joint obstruction NOT DERIVED | Rust `op35_op09_phase_laws_and_drift`; Lean `prBox_norm`, `prBox_no_signaling_alice`, `prBox_no_signaling_bob`, `prBox_beyond_quantum`, `op35_constant_phase_refused`, `op35_linear_phase_refused`, `phase_second_diff_shift`, `phase_second_diff_linear`, `op09_bounded_drift`, `op09_free_drift_fits_anything` |
| `OP-06` | Original stationary `(R,S,W)` realization, normalized gauge group, 3- and 4-cycle holonomy, `EXP-04` relay bound (`2`), relay-order gap (`-1/24`), full `CM-P-03` derivation (`d45^2_pred = 64`, `delta45 = 1`, `det = -1`) | CLOSED ON FINITE WITNESSES; general graph solver open | Rust `a04_op06_s604_origin_shifts_keep_cycle_sums`; Lean `normalized_origin_shift`, `unnormalized_shift_breaks`, `cycleSum3_gauge_invariant`, `cycleSum4_gauge_invariant`, `round_trip_reads_symmetric`, `exp04_relay_bound`, `op06_relay_dominance_gap` |
| `OP-07` | Single bearing at `t = t_*` distinguishes inertial `(0,1,0)` from twirled `(sin θ, 0, cos θ)` sharing identical `(r, tau, F_12, F_21)`; corrected acceleration formula nonzero (`769/15625` on `(3/5, 4/5)`) | CLOSED ON FINITE WITNESS | Rust `op07_s602_one_bearing_separates_the_twirl`; Lean `op07_twirl_accelerates`, `op07_bearing_distinguishes`, `stage6_cm4_asymmetry` |
| `OP-08` | Local 3-MUB certificate vs bipartite local-tomography certificate (`rho_0 = I/4`, `rho_1 = (I + Y⊗Y)/4`); local tomography alone does not force complex QM | PARTIALLY CLOSED (counts `6`/`11` are upper bounds; minimality lower bounds open) | Rust `a26_op08_real_states_that_local_tests_cannot_separate`; Lean `op08_real_local_tests_blind`, `op08_joint_test_separates`, `op08_rho1_positive` |
| `OP-09` | Calibration-invariant tidal-phase residual (`Delta_{kk'}` algebraic and linear-phase second difference `p1+p3-2*p2`); bounded-drift rejection `|R| > 2*eps` and unbounded-drift countermodel | PARTIALLY CLOSED (`arccos` formula limited to principal branch `[0, pi]`, `V = 1`) | Rust `op35_op09_phase_laws_and_drift`; Lean `op35_constant_phase_refused`, `op35_linear_phase_refused`, `phase_second_diff_shift`, `phase_second_diff_linear`, `op09_bounded_drift`, `op09_free_drift_fits_anything` |
| `OP-10` | One-loop joint record `(K_{ab}, Δφ)` separates metric `(Rot90, π/4)` from fixed flat `(I, 0)` and flat+drift `(I, π/4)`, not from adjustable flat transport; no backreaction identified | CLOSED ON DISCRETE KINEMATIC MODEL (differential-geometric phase integral open) | Rust `op10_octant_loop_turns_frame_and_phase`; Lean `octant_turns_frame`, `octant_phase`, `op10_flat_with_drift_refused`, `op10_free_transport_fits` |

### 14.3 Stage 6 Audit & Reconciliation Claims (`S6-01`–`S6-05`, Two Ships paper §5)

Source: docs/stage6_audit_20261218.md (historical source) and [the Two Ships paper](docs/papers_and_derivations.md) §5.

| ID | Disposition | Summary | Rust / Lean Check |
|---|---|---|---|
| `S6-01` | CONFIRMED | Agreement across `A-20`/`A-21`/`CM-P-03`/`A-28`–`A-30`, including exact PR signed weights `3/16` (`8x`), `-1/16` (`8x`), sum `1`, `N* = 1/2` | Rust `a20_a21_s601_signed_tables_repair_bell_at_a_price` |
| `S6-02` | REJECTED (formula) | Stage 6 Countermodel #4 `L(s) = 9/8 s + 15/8 sqrt(s^2+16)` gives `102/8 != 48/8` at `s = ±3` (asymmetric conflation with directed `F(e)` vs symmetric centered `L(m) = 2 sqrt(v^2 m^2 + b^2)`) | Rust `op07_s602_one_bearing_separates_the_twirl`; Lean `op07_twirl_accelerates`, `op07_bearing_distinguishes`, `stage6_cm4_asymmetry` |
| `S6-03` | HELD | Unverified Rindler `H^2` / Schwarzschild `(2,1)` `B^(1)` signature extensions lie outside `paper.md` `EXP-06`/`A-15` | — |
| `S6-04` | CORRECTED | Normalized origin-gauge shift `u_i = h_i/a_i` (`b_{ij}' = b_{ij} + a_j(u_j - u_i)`) preserves `R_{ij}`, `S_{ij}`, and cycle sums of `W_{ij}` | Rust `a04_op06_s604_origin_shifts_keep_cycle_sums`; Lean `normalized_origin_shift`, `unnormalized_shift_breaks`, `cycleSum3_gauge_invariant`, `cycleSum4_gauge_invariant`, `round_trip_reads_symmetric`, `exp04_relay_bound`, `op06_relay_dominance_gap` |
| `S6-05` | DOWNGRADED | `{O_1, O_2, O_3}` retained as an organizing taxonomy, not a proved minimal/independent theorem | — |

### 14.4 Compact Correction Receipts (`CR-01`–`CR-20`)

All twenty correction receipts from Two Ships paper §P.3 remain active without weakening: `CR-01` (`K=1` stationarity scope), `CR-02` (reciprocity experimental), `CR-03` (conformal-only null coords), `CR-04` (Rindler delay residual), `CR-05` (unforced nonaffinity), `CR-06` (paired stationary-point identity), `CR-07` (cell vs angle), `CR-08` (tidal non-uniqueness), `CR-09` (no empirical GR dynamics core), `CR-10` (projective line preservation), `CR-11` (Lorentz non-uniqueness), `CR-12` (route/loop invertibility), `CR-13` (PR signed residual `N*=1/2`), `CR-14` (`L^1 -> L^2` reparameterization), `CR-15` (real-plane vs complex phase), `CR-16` (polarization vs `x^4`), `CR-17` (tensor composition conditions), `CR-18` (clock holonomy not stipulated), `CR-19` (free-fall nonaffinity), `CR-20` (missing-context caution vs supplied arithmetic).

### 14.5 Research-Nugget Integrations (`RN-025`–`RN-029`, Two Ships paper §6, 2026-12-25)

Registered at the evidence level each atom earns. Lean/Python owners predate
this section; the 2026-12-25 receipts are re-runs from this registration pass
(Lean `4.35.0`, pinned toolchain; Python replay
`atlas/ANA-300-TFQM/docs/ir/check_two_ship_memory.py`, exit `0`).

| ID | Claim (atomized) | Paper Status | Rust / Lean Check |
|---|---|---|---|
| `RN-025a` | Abstract witness: on `Hist3 = {Gc, Gs, Gr}` with proper-time record `T = (2,2,3)` and spin record `Q = (false,true,true)`, neither record's kernel refines the other's; no two-element carrier exhibits both failures | PROVED | Lean `Aleph.Counterexamples.p4_three_history_clock_spin_underdetermination` (built 2026-12-25, axioms `[propext, Quot.sound]`) |
| `RN-025b` | Physical reading: physical proper-time and restricted spin-transport records vary independently in the sense of RN-025a | ASSUMED (context) | — (programme record taxonomy, Two Ships paper §1; not finite-checked; RN-025a does not establish realizability for any specific protocol) |
| `RN-026` | `e^{iP} = e^{-imc²ΔT/ħ} Ξ(W₁,W₂)` for the reunion phase `P`, proper-time difference `ΔT`, and spin-transport factor `Ξ` | CONDITIONAL | — (sole hypothesis is the priced Term: semiclassical propagator factorization, Two Ships paper §6.2; no derivation of the factorization is claimed) |
| `RN-027` | The quotient `Q8 → Q8/{±1}` (owner: `Q8.rotation`) preserves the conjugation/rotation action and erases the sign distinction read by coherent interference (`1` vs `-1`: same rotation, contrasts `+1`/`-1`); no homomorphic section repairs it | PROVED / CHECKED | Lean `Aleph.TwoShipMemory.Q8.sign_loss`, `sign_composition`, `no_homomorphic_section`, `Aleph.IndependentComparison.rotationToContrastCollision` (each `[propext]`, re-run 2026-12-25); Python replay sign-collision line. Cross-registration of ANA-000 `TS-04` / ANA-300 IR review `TS-04` — same owners, not a duplicate claim |
| `RN-028a` | Joint classes for the Q8 contrast model by control menu: `3` (`[0]/[0]`), `5` (`cyclicI/[0]`), `8` (`cyclicI/cyclicJ`), `8` (all/all) | PROVED / CHECKED | Lean `Aleph.TwoShipMemory.Q8.joint_counts` (axioms `[propext, Classical.choice, Quot.sound]`, re-run 2026-12-25); Python replay reproduces joint `3,5,8,8`. General-`T` formula is a paper proof in the ANA-300 IR review `TS-03`, not re-derived here |
| `RN-028b` | Independent participants against unrestricted partners: any exact independent encoding is injective on the 8 histories, so ≥ 8 messages per ship; sending the history attains 8 | PROVED / CHECKED | Lean `Aleph.TwoShipMemory.Q8.local_encoders_injective` (`[propext, Quot.sound]`), `diagonal_left`, `diagonal_right` (`[propext]`), `Aleph.IndependentComparison.q8_minimum_messages` (`[propext, Quot.sound]`); Python replay per-ship `A = B = 8` in all four menu rows |
| `RN-029` | Determine sufficient retention without assuming a complete externally supplied description of all future comparison demands | OPEN | — (registered in the ANA-300 claim ledger, Part 4 register, entry `RN-029`; trivial non-solutions named there and in Two Ships paper §6.5; no result claimed) |

### 14.6 Video Comparison of Comparisons (`TS-V-01`–`TS-V-12`, Two Ships paper §7, 2026-12-31, revised after review)

Lean `fm/lean/Aleph/TwoShipsVideos.lean` (library `TwoShipsVideosSource`, Lean
`4.35.0`, core only, `29` theorems, axioms at most `[propext, Quot.sound]`,
built 2026-12-31 with `lean` directly on the module and its one import
`Aleph.«0.4.0.0.0.CyclePeriod»`, exit `0`; two hand mutants of the quantum
realization fail as they should). Rust `code/rust/src/two_ships_videos.rs`
(`cargo test --offline`, `12` passed, `0` failed, std only, checked `i128`
rationals, no floats).

| ID | Claim | Paper Status | Rust / Lean Check |
|---|---|---|---|
| `TS-V-01` | Each film holds exactly the other ship's tick count; both agree on who aged | PROVED | Lean `videos_count_the_other_clock`; Rust `films_hold_the_other_clock_and_the_same_doppler_pair` |
| `TS-V-02` | Both films show the same rates `1/k` out, `k` back | PROVED | Lean `same_doppler_pair`; Rust same test (rates measured from frames) |
| `TS-V-03` | Turner's switch fraction is smaller than home's: symmetric `1/2` vs `k²/(k²+1)`, and every two-leg reunion with `k_out > 1 > k_back`; readable from the films only under the sampling condition, divided by an explicit reunion timestamp | PROVED (trajectory, general two-leg) / CHECKED (films, under `sampling_condition`) | Lean `turner_sees_switch_first`, `turner_first_two_leg`, `switch_fractions_equal_without_motion`; Rust `films_alone_decode_the_switch_under_the_sampling_condition` (refuses the sub-tick trip, the late-reunion trip `(3/2,3),(1/2,5/3)` and stationary `k = 1`) |
| `TS-V-04` | Reverse triangle: corner path shorter by `(a−b)²` squared ticks | PROVED | Lean `reverse_triangle_sq`, `home_minus_traveller`, `mismatch_pos`, `no_mismatch_without_motion`; Rust `reverse_triangle_and_tick_holonomy_on_the_census` |
| `TS-V-05` | Elapsed-tick cochain on parting→turn→reunion has period `−(k−1)²j`, not exact | PROVED | Lean `tick_period`, `tick_cochain_not_exact` (reuses `Aleph.CyclePeriod.exact_iff_period_zero`) |
| `TS-V-06` | Displacement closure and frame closure (composed `k_next/k_prev` from home and back is `1` for every leg list); leg Doppler product is not a frame test (`(2,16),(1/3,9)`: product `2/3`, loop `1`) ; closure follows from the supplied Minkowski construction (all leg frames against one reference), it does not select flatness; contrast `metric_induced_loop_sep` | PROVED (corrected; direction stated) | Lean `loop_closes`, `frame_changes_telescope`, `frame_loop_closes`, `frame_loop_not_leg_product`, `leg_ticks_sq`; Rust `frame_closure_is_not_the_leg_doppler_product` |
| `TS-V-07` | No area law: mismatch linear, area quadratic; equal area `105` with mismatch `1` vs `3` | PROVED | Lean `mismatch_linear_area_quadratic`, `no_area_law_witness`, `equal_area_unequal_mismatch`; Rust `no_area_law` |
| `TS-V-08` | With the trial-ID join fixed, table invariant under reordering either log and retimestamping; `S = 12/5`; breaking the join (swap two Bob outcomes) keeps local counts and gives `S = 2` | PROVED (restated) | Lean `chsh_table_perm_invariant`, `chsh_table_retimestamp`, `eta_table_chsh`, `join_matters`; Rust `bell_tables_with_a_fixed_trial_id_join` |
| `TS-V-09` | Joined table blind to aging, timestamps inside the trips (`200`, `160` ticks); light-ray schedule in Rust. Two scopes: Lean `5i`/`4i` is an in-bounds retagging witness, Rust executes the light-ray schedule; events are null-separated, so this is a flat realization under a supplied channel, not a Bell-locality test (that needs EXP-12's spacelike-separation record) | PROVED (corrected witness; scope stated) | Lean `chsh_blind_to_aging`; Rust `bell_table_cannot_see_who_aged` |
| `TS-V-10` | Within the §7 terms nothing gravitational is forced: the whole joint record has one flat realization | NOT DERIVED (decisive negative on the stated terms) | follows from TS-V-06, TS-V-08, TS-V-09, TS-V-11 |
| `TS-V-11` | Rational quantum realization of the `η = 3/5` table: `7/8 Φ⁺ + 1/8 Φ⁻`, `Z`/`X` against `(3Z ± 4X)/5` | PROVED | Lean `eta_table_is_quantum`, `rho_is_mixture_of_projectors`, `measurements_are_projective`; Rust `eta_table_has_a_rational_quantum_realization` |
| `TS-V-12` | Owed discriminating experiments: metric-induced contractible loop (`metric_induced_loop_sep`) or EXP-09 tidal test; joint transport+phase with fixed transport class (OP-10 limit); RN-026 cross record (CONDITIONAL, `ħ`, `m`, no `G`); VI.5 `M₁` residual | OPEN | — |

### 14.7 Two Gravitating Clocks (`TS-C-01`–`TS-C-12`, Two Ships paper §8, 2026-12-31)

AuthorityEffect: None. Lean = `fm/lean/Aleph/TwoShipsClocks.lean` (Lean 4.35.0, core, axioms ⊆ `[propext, Quot.sound]`). Rust = `code/rust/src/two_ships` (24 tests, exact). Theorems here are about a circuit or a lattice action. The coherent response of gravity to a superposed source is a supplied term.

| ID | Claim | Status | Owner |
|---|---|---|---|
| `TS-C-01` | Mixed phase unchanged by row and column resets; zero exactly when it splits | PROVED | Lean `mixed_reset`, `mixed_reset_mod`, `mixed_zero_iff`; Rust `local_resets_keep_the_mixed_phase_and_move_the_score`, `retained_records_do_not_see_the_joint_phase` |
| `TS-C-02` | Scores `2√2, −2√2, √2`; zero without aging or without interaction; two distinct half scores | PROVED | Lean `score_operator`, `score_alice_pi`, `score_bob_pi`, `score_quarter_pi`, `score_no_aging`, `score_no_interaction`, `score_half_dwell`, `half_scores_differ`; Rust `three_photograph_scores`, `nulls`, `score_law_on_every_phase` |
| `TS-C-03` | `⟨YZ⟩ = +sin χ/2` on the Alice itinerary (design-note sign corrected) | PROVED | Lean `yz_alice`, `yz_no_aging` |
| `TS-C-04` | `V² + S/(2√2) = 1` on the Alice itinerary, no coupling constant | PROVED | Lean `visibility_concurrence`, `visibility_score_link`; Rust `visibility_and_score_are_linked_without_a_coupling` |
| `TS-C-05` | Separable states give `S ≤ √2` with trusted analyzers; feedback attains it and matches the aging sign and the quarter-turn score | PROVED | Lean `product_bound`, `mixture_bound`, `feedback_attains`; Rust `rivals` |
| `TS-C-06` | `S = √2(v_A + v_B)`; thresholds `1/2` (trusted) and `1/√2` (Bell); failures kept | CHECKED | Rust `coherence_budget`, `sampled_records_joined_by_trial_id` |
| `TS-C-07` | A fixed-background entangling circuit gives the same state on every protocol tested | CHECKED (algebraic identity) | Rust `rivals` |
| `TS-C-08` | Linearized 4D Regge static response is the lattice Laplacian exactly | CHECKED (exact polynomial identity); Lean OWED | Rust `kernel_identities_hold_as_polynomials`, `full_solve_at_generic_wave_vectors`, `a_changed_entry_breaks_the_identities` |
| `TS-C-09` | Mixed difference of four total branch energies `= −4πG ε_A ε_B G_lattice(R)`; supports cancel; reciprocity; held-out scores | CHECKED; bilinear core PROVED | Lean `mixed_of_quadratic_energy`, `source_probe_reciprocal`; Rust `four_branch_actions_reduce_to_the_lattice_newton_energy`, `held_out_scores_from_a_frozen_coefficient`, `larger_box_and_mesh` |
| `TS-C-10` | A battery beside either clock makes `χ = 0` | PROVED | Lean `battery_beside_clock`; Rust `a_battery_beside_the_clock_removes_the_effect` |
| `TS-C-11` | `T_π = hRc⁴/(2Gε²)`: `5.0×10⁴⁴ s` for Sr at 1 mm; `1.13 J` gap for one year | CHECKED (CODATA `G`) | Rust `interaction_time_in_si` |
| `TS-C-12` | Archive deficit and clock deficit share one phase-averaging form; the archive's amplitude and spreading are not forced; two free couplings fit both readings, four clocks test a shared one | CHECKED / NOT DERIVED (no value of `α`) | Lean `couplings_fit_any_pair`, `shared_coupling_factorizes`; Rust `archive_triangle_does_not_fix_its_amplitude`, `the_clocks_use_the_same_operation_with_a_two_point_measure`, `two_free_couplings_fit_the_two_linked_readings` |

## 15. DAG Regge/GR imports and Regge Walk review (2027-01-01)

AuthorityEffect: None. Source pass: strict Regge/GR/GR-QM search of
`dag/derivation_dag.json` (4,802 nodes; 64 candidates: 31 DERIVED,
32 OWED, 1 IMAGINED — the OWED/IMAGINED set is fenced, not copied) and a
full review of `experiments/sg0/regge_walk/` RW-001–RW-040. Statuses use
the §1 vocabulary. A source hash identifies the bytes reviewed; it does
not certify the mathematics in those bytes. The Lean copies below were
**not compiled in this pass** (no build was run); their verification
status is exactly their DAG status at source.

### 15.1 Copied DAG derivations (Lean in this package)

| ID | Claim and required terms | Status and evidence | Provenance / boundary |
|---|---|---|---|
| **P30** | DER-53: tetrahedral Bianchi identity; cochain curvature vs Regge deficit split; combinatorial discrete Gauss–Bonnet; lattice light-cone calibration. | **IMPORTED.** DAG status LEAN4_AND_RUST_VERIFIED at source. Lean copy `lean4/WitnessedDifference/DiscreteGaussBonnet.lean` (glob-built by Monograph; not compiled in this pass). | Source `fm/lean/Aleph/WitnessedDifference/DiscreteGaussBonnet.lean`, sha256 in the copy's provenance block. Finite simplicial statements only; no continuum GR claim. |
| **P31** | DER-11301: curvature as a frame that comes back turned — cube-corner holonomy, trivial fold holonomy, non-commuting hinges. | **IMPORTED.** DAG status DERIVED_CONDITIONALLY at source — weaker than P30; the conditionality is the node's own. Lean copy `lean4/WitnessedDifference/CornerHolonomy.lean` (not compiled in this pass). | Source `fm/lean/Aleph/WitnessedDifference/CornerHolonomy.lean`. Holonomy is not curvature (standing fence, §11/§14); this row does not promote it. |
| **P32** | TFQ-0682: discrete Regge Bianchi identity and flat system. | **IMPORTED.** DAG status LEAN4_AND_RUST_VERIFIED at source. Lean copy `lean4/Reasoning/ReggeBianchi.lean` (not compiled in this pass). | Source `fm/lean/Math/ProjectionObstruction/Curvature/ReggeBianchi.lean`. Finite identity on the stated complex only. |
| **P33** | TFQ-0608: relational-spacetime framing node (zero container, witness holonomy) — **with the source DAG's own qualification restored**: the node's one checked theorem, `delta2_delta1_eq_commutator_core`, assumes `h_cancel`, which is its own goal after unfolding (`exact h_cancel`), so on its own it carries no identity. | **IMPORTED, at the node's qualified scope.** DAG status LEAN4_AND_RUST_VERIFIED at source, with the scope note above stated in the node's statement. Lean copy `lean4/Reasoning/CurvedDerivation.lean` (not compiled in this pass). | Source `fm/lean/Math/ProjectionObstruction/Curvature/CurvedDerivation.lean`. The additive identity itself is carried by DER-120 (P34), not by this node; and per the source DAG, that identity is not a statement about a Regge deficit, and no deficit angle or spacetime reading is derived here. No container, no ambient spacetime is supplied or derived. |
| **P34** | DER-120: coboundary curvature d1 d0 = K and Δ2 Δ1 = commutator, from additivity. | **IMPORTED.** DAG status LEAN4_AND_RUST_VERIFIED at source. Lean copy `lean4/Reasoning/CurvatureCochain.lean`, imports rewritten to the Reasoning copies of P32/P33 (not compiled in this pass). | Source `fm/lean/Math/ProjectionObstruction/Curvature/CurvatureCochain.lean`. Cochain identity; not a metric curvature claim. |
| **P35** | DER-16570: shared passage-clock calibration and finite reunion rates. | **IMPORTED.** DAG status LEAN4_VERIFIED at source. Lean copy `lean4/Reasoning/EncounterClocks.lean`, import rewritten to `Reasoning.WalkHolonomy` (not compiled in this pass). | Source `fm/lean/Math/Reasoning/EncounterClocks.lean`. Calibration is a supplied term (cf. OWE-11003); no twin-paradox physics is derived. |

### 15.2 Located in the DAG, not copied (fences)

| ID | Item | Disposition |
|---|---|---|
| **P36** | DER-9708 (rational Lorentz boost preserves the interval) and DER-14700 (cone/interval calibration, DERIVED_CONDITIONALLY) | Located at `fm/lean/Aleph/WitnessedDifference/RationalLorentzBoost.lean` and `ConeIntervalCalibration.lean`. Not copied: the import chain runs through ConeDilation and RationalBoostGroup to an `Aleph` module this core-only package does not carry. **OPEN** as an atlas import until that chain is ported. |
| **P37** | DER-16578 (Regge renormalisation gate), DER-16729 / DER-16745 (Regge hinge deficit / Gauss–Bonnet holonomy) | DER-16578 imports six `Aleph` modules — not copied. DER-16729/16745 theorems exist only inside the aggregate `fm/lean/Aleph/1.1.0.0.201.LggrVIII.lean`; no standalone source file exists to copy. Statuses stand at source; nothing is claimed here. |
| **P38** | DER-12702 (exact SU(2) 6j fixtures) | RUST_VERIFIED only (`code/rust/checks/checks_g02/six_j.rs`); no Lean file exists to copy. The Racah formula behind it is supplied, not derived (OWE-10703). |

### 15.3 Regge Walk results not in P01–P29 (REPORTED, unverified)

All rows: **REPORTED** — model-reported in `experiments/sg0/regge_walk/`,
host-unverified, not recomputed in this pass, not mechanized. Expedition I
rows carry the walk's own "none is checked by code" fence; Expedition II
rows carry a recorded checker EXECUTED_PASS with evaluator caveats and
mostly pending host receipts (see the review antibodies in
`experiments/sg0/regge_walk/antibodies_and_operads.md`). The second Regge
walk, `experiments/sg0/regge_walk_qm_gr/` (Regge Walk 2), is dispositioned
in §15.4 below; it registers no row here.

| ID | Walk result (walk's wording, abridged) | Source |
|---|---|---|
| **P39** | Integral SNF tables for the comparison complexes (incl. H1 = Z/3 + Z forms), raw-vs-primitive defect distinction | RW-006/007 |
| **P40** | Broken-face orbit law E + 2uZ and gcd(2u, m) behaviour; joint break gcd (h = 12) does not factor into per-face gcds (4, 8) | RW-008–RW-013 |
| **P41** | Subdivision lift dichotomy; bounded break-avoidance, checked only within the stated bounds | RW-014–RW-017 |
| **P42** | Augmented-cokernel non-determination: same base SNF, different augmented quotient (diag(2,2) vs (1,2,2) separating pair, 0 vs Z/2) | RW-018–RW-024 |
| **P43** | Characteristic-subgroup exceptions, searched only to p² ≤ 64, p³ ≤ 81; primewise filtered profiles | RW-025–RW-030 |
| **P44** | CHSH signed-Fourier-weight table attaining 82/29 in the walk's finite model | RW-038 |
| **P45** | Face-word curvature residual; quasi-pseudometric (duration) underdetermination; internal-vs-geometric non-identifiability witness; tagged product and D_COND frontier | RW-034, RW-036, RW-037, RW-039/040 |

### 15.4 The second Regge walk (`regge_walk_qm_gr/`) — disposition

Reviewed in this pass (31 recorded trials). Regge Walk 2 is a
controlled-compression screen on the Ponzano–Regge spin-2 (6j) formula,
not a derivation walk: SCREEN (20 calls, USD 0.0196 of a 0.08 cap — all
four prompt inscriptions passed the spin-2 recall trials; generalisation
8/8 on held-out spins at one trial per prompt), BOUND_SCREEN (5 calls —
one malformed-JSON failure, an extra bracket, recorded as an observation
and not a repaired pass; the scrambled control correctly refused), and
NEXT_SCREEN (6 calls, USD 0.0099 of a 0.05 cap — all three Gamma38
inscriptions failed the fixed JSON scorer on format/length; the
plain-English control exhausted its 32,000 completion tokens with no
visible answer). Its own SCREEN.md states the fences: no transfer test
ran, and no discovery is claimed. **Disposition: nothing to register in
this ledger.** The 6j / Ponzano–Regge subject is already P23; the
screens measure prompt compression and recall, not mathematics, and
their reusable yield is process-level (format fragility under
compression; scorer-format failure is not mathematical failure; token
exhaustion as a failure mode), recorded in Part D of
`experiments/sg0/regge_walk/antibodies_and_operads.md`. Its
`PonzanoRegge.lean` / `PonzanoRegge.py` are its own artifacts, untouched.

### 15.5 Verification of the copies (2027-01-01, follow-up pass)

The "(not compiled in this pass)" notes in §15.1 are superseded for
P30–P35: in a fresh clone of PR #1972's branch at head `9ee0388d`,
`lake build` in `atlas/ANA-200-SR-GR/lean4` (Lean 4.35.0) completed
successfully — 75 jobs, Monograph library included — so the six copies
compile in this package as placed. In ANA-300, `lake build
GrQmDagImports` completed successfully (4 jobs); the only warnings are
four pre-existing `dif_pos` / `dif_neg` deprecations in the DER-16579
source file, which this pass did not edit. Compilation changes no
claim's evidence class: P30–P35 and TFQM-89/90 still stand at their DAG
status at source, and the §15.2 fences are unchanged.


---

## TRC — Two Rules consolidation (2027-01-01)

| ID | Claim | Classification | Owner |
|---|---|---|---|
| TRC-S01 | Two Ships reconstruction question is an obstruction question: p(x)=p(y), d(x)!=d(y) on a declared model class | ALREADY ESTABLISHED (framing made explicit) | `Aleph.Obstruction`; `TwoShipMemory`; this section |
| TRC-S02 | D0 reunion mismatch is a loop period, not curvature; D0 does not force a gravitational carrier | ALREADY ESTABLISHED | TS-V-05, TS-V-10 |
| TRC-S03 | D2 bearing separation witness: identical scalar comparison records, distinct inertial/twirled paths, one bearing measurement distinguishes them | ALREADY ESTABLISHED (finite case; do not rediscover) | OP-07 (ledger §14.2; Lean `op07_bearing_distinguishes`, Rust `op07_s602_one_bearing_separates_the_twirl`) |
| TRC-S04 | D3 holonomy established as additive closed-walk record; holonomy is not necessarily curvature | ALREADY ESTABLISHED | `RelayGauge`, `CyclePeriod` |
| TRC-S05 | D4 metric reconstruction / curvature derivation | REFUSED / UNRESOLVED (NOT DERIVED) | A-30 |
| TRC-S06 | D5/D6: tested scores do not distinguish gravitational coupling from the fixed-background entangling rival (TS-C-07, reproduces the tested states and the `2√2` clock scores); classical feedback (TS-C-05) is a strictly weaker rival — separable bound `S ≤ √2`, attained — and does not reproduce the `2√2` scores | ALREADY ESTABLISHED (negative controls, rivals kept distinct) | TS-C-05, TS-C-07, TS-C-10 |
| TRC-S07 | GR, QM or their unification derived from the Two Rules experiment | REFUSED / UNRESOLVED (not claimed anywhere in this consolidation) | — |
| TRC-S08 | General D1 separation, and D2/D1 separation beyond the OP-07 / OP-10 finite cases and the D1 declared leg-split class case (TRC-S09) (OP-10: joint transport-and-phase separation against fixed flat and flat+drift rivals, not adjustable flat transport) | REFUSED / UNRESOLVED (OPEN; not constructed) | owed, cf. TS-V-12 |
| TRC-S09 | D1 finite case on the declared leg-split class: totals and reunion difference do not determine the intermediate clock comparison δ1 (witness pair (6,4,3,5) / (4,6,5,3), report (10,8,+2), δ1 = +3 vs −1); the refined report (p, δ1) descends; sign separates the pair but does not determine δ1 on the class, and no single Boolean supplement does; the equal-split restriction determines δ1 (`2·δ1 = totA − totB`) and is retained as the negative control | CLOSED ON FINITE WITNESS (declared leg-split class only; the general D1 separation remains open, TRC-S08) | Lean `Aleph.TwoRulesConsolidation.d1_obstructed`, `d1_no_factorization`, `d1_refined_descent`, `d1_sign_does_not_determine`, `d1_no_one_bit_factorization`, `d1_equal_split_determines` (`fm/lean/Aleph/TwoRulesConsolidation.lean`); experiment record `experiments/sg0/two_ships_d1/` (PR #1981) |

---

## TS-IV — Two Ships Walk IV: Lemma 2.2 frame-transport consolidation (2027-01-01)

Source: `experiments/sg0/walks/two_ships_walks/two_ships_walks_iv/` (original expedition source ledger SHA-256 `e3056cc5e1e437f66a1ad13b12c401e28cc201246503f5bb5ec99cd565b90623`; HY4 `d7ada4c4cb92fea2f2ffce803c75cfd49ffa7b85cb1debc3eafa8668c81658b6`). Full statements and proof in paper §TS-IV. Checker: `code/python/frame_transport_check.py` (exact SymPy, Python 3.12.3 / SymPy 1.12, **49/49 pass, exit 0**; run: `python3 code/python/frame_transport_check.py` from `atlas/ANA-200-SR-GR/`). Lean: `lean4/FrameTransport.lean` (**drafted, build owed — not run, no receipt claimed**).

| ID | Claim | Classification | Owner / evidence |
|---|---|---|---|
| `TS-IV-01` | t-definition audit: in the estate's only statement of Lemma 2.2 (`two_ships_walks_iv/prompt.md`, PR #2004), `t_a := sum_c f_ac^c` is the trace of the frame's own structure functions and `D_a := v_a + (1/2)(div v_a + t_a)`; the law `t' = Lambda t - O` FOLLOWS from that definition by contracting the frame-change bracket formula. It is NOT additional structure. The walk's refuting rounds all impose `t' = 0` or `t' = Lambda t` in the primed frame, contradicting the definition (shear: defined `t'_1 = -1`). | PROVED (written proof, paper §TS-IV.1) + CHECKED (checker: defined-`t'` cases) | paper §TS-IV.1; walk TR-001 record (contains the contraction and `t'_1 = 2`) |
| `TS-IV-02` | Corrected Lemma 2.2 (reinstated): `div v'_a + t'_a = sum_b Lambda_a^b (div v_b + t_b) + v'_a log|det Lambda|` and `D'_a(|det Lambda|^{-1/2} psi) = |det Lambda|^{-1/2} sum_b Lambda_a^b D_b psi` for arbitrary smooth `Lambda(q)`, one chart, Schrödinger presentation, the frame smooth, pointwise linearly independent and involutive with uniquely defined structure functions, `t` the structure trace in both frames; does NOT automatically extend to redundant constraint generators or non-involutive distributions. Not `Lambda(q,p)` (Lemma 2.3, OPEN); no global/quotient statement. Attribution FHP 1993 Props. 5 & 7. | PROVED (written proof) + CHECKED (49/49, generic `psi`) | paper §TS-IV.2; `frame_transport_check.py` |
| `TS-IV-03` | Ordinary lift exact defect: with `t = 0` in both frames, `D'_a(s psi) - s sum_b Lambda_a^b D_b psi = (s/2) O_a psi`, `s = |det Lambda|^{-1/2}`; ordinary intertwining for all `psi` iff `O_a = 0`. | PROVED + CHECKED | paper §TS-IV.3; checker |
| `TS-IV-04` | Shear counterexample (permanent antibody): `Lambda = [[1,y],[0,1]]`, `v = (d_x, d_y)`: `det Lambda = 1`, `O_1 = 1`, ordinary defect `1/2` at `psi = 1`. Determinant-one does NOT imply ordinary covariance. Refutes the ordinary lift only, not TS-IV-02. | CHECKED (exact) + PROVED (direct computation) | paper §TS-IV.3; checker; walk TR-002/TR-003 |
| `TS-IV-05` | Prescribed-compensator criterion: residual for a prescribed `t~'` is `(s/2)[O_a + t~'_a - sum_b Lambda_a^b t_b] psi`; `t~' = Lambda t - O` is necessary and sufficient — and is the law the definition induces (TS-IV-01). | PROVED + CHECKED (incl. arbitrary prescribed `t~'`) | paper §TS-IV.3; checker |
| `TS-IV-06` | Composition law: `O(M Lambda; v) = O(M; Lambda v) + M O(Lambda; v)` and `T_M o T_Lambda = T_{M Lambda}` for `T_Lambda(t) = Lambda t - O(Lambda; v)`. | PROVED (algebraic, from product rule + det multiplicativity) + CHECKED (noncommuting successive frames); Lean finite core DRAFTED, build owed | paper §TS-IV.4; checker; `lean4/FrameTransport.lean` (not compiled in this pass) |
| `TS-IV-07` | Frame change != coordinate change: `diag(1, 1+xy)` is not a coordinate Jacobian on any open set meeting `y != 0` (mixed partials `0` vs `y`); coordinate change / frame change / constraint re-presentation / density transformation are four distinct notions and Lemma 2.2 needs no integrability. | PROVED + CHECKED | paper §TS-IV.5; checker; walk TR-005/TR-010 |
| `TS-IV-08` | Mutations: (1) signed determinant factor fails for `det Lambda < 0` — reciprocal test at `diag(-1,1)` (`-1 != 1`) and direct half-density-factor test at `det Lambda = -1`: `|det Lambda|^{-1/2} = 1` vs signed `(det Lambda)^{-1/2} = -i` (principal complex square root; real half-density convention, not a universal ban on complex factors); (2) dropping a derivative-of-Lambda cross term from `f'` breaks the `t'` law by exactly the dropped term. Both caught by named assertions in the checker. | CHECKED | checker; walk TR-007/TR-008 |
| `TS-IV-09` | Downstream audit: no pre-existing ANA-200 claim depended on Lemma 2.2 (PR #1990 R-13 was a review finding, not a ledger row); ANA-300 has no dependence (`TFQM-93` cross-reference); ANA-301 audited, NO dependency found (negative result); PO-000 (ANA-021) cross-reference row OWED, not done (DAG Sprint 4 census regime). Lemma 2.3 OPEN. | AUDITED (this pass) | paper §TS-IV.8 |
| `TS-IV-10` | HY4 expedition: both rounds malformed, raw responses read, no mathematics beyond the original expedition, NO authority taken. Walk deliverables `derivation.md` / `transport_check.py` / `receipt.md` were never produced by the walk; the consolidation supplies the checker and this registration instead. | ARCHIVE | paper §TS-IV.6–TS-IV.7 |
