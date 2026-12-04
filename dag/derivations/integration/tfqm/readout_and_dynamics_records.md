# TFQM records cited by the readout and dynamics papers

The six stage sections reproduce the statements, status labels and bottlenecks at the migration pin. The linked source ledger carries the full routes and bindings. [Pinned ledger](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md)

## L1_EMERGENCE

### L1-WDP-WINDOW-PHI1-GAMMA2

`DEFINITION`

A finite cochain window (C0,C1,C2,d0,d1) with d1 d0 = 0 has quotient Q1 = C1/im(d0). Phi1([x]) is the quotient seminorm (min over potentials of the weighted l1 norm of x - d0 h). Gamma2 is the l1 norm of d1 applied to a minimizer, and R_cl = Gamma2/Phi1. Missing or ill-typed window data gives a typed NoRule refusal. Gamma2 here is a norm; QM_020 uses 'Gamma' for a set of residual sectors.

The weighted l1 form of the norm is declared in the window definition, not derived from MSS-0 or Difference. Upstream window construction is in the WDP fragment.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-wdp-window-phi1-gamma2)

### L1-OBSERVER-AXIOMS-H1-H5

`ADMITTED_PRIMITIVE`

Declared observer axioms on a finite edge-indexed projection: H1 edge locality, H2 coordinate permutation symmetry, H3 disjoint-coordinate additivity, H4 graph-isomorphism invariance with an l1-isometric fiber action, H5 seminorm homogeneity. They are inputs to the l1 classification results, not consequences of Genesis.

No derivation of H1-H5 from Genesis / MSS-0 found in the sources read. Expect an observer node in the WDP fragment (see cross_refs).

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-observer-axioms-h1-h5)

### L1-GS000-EDGEWISE-L1

`PROVED_LEAN`

Under H1-H5 the aggregate seminorm is an edgewise weighted l1 sum (Thm 1), with orbit-constant weights under graph symmetry (Thm 2); with edge-transitivity the weights collapse to unweighted l1 (Thm 3). Counterexamples CE1-CE5 show each axiom is used.

Lean states only fixed small cases: a two-edge weighted l1 sum, a three-coordinate seminorm that is additive and homogeneous by hypothesis, and the l-infinity counterexample on two coordinates. Theorems 1 to 3 under H1-H5 on a general edge set, and the counterexamples CE1-CE5, are not in Lean.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-gs000-edgewise-l1)

### L1-GS001-GAUGE-L1

`OPEN`

A faithful, edge-additive, maximal bounded-linear symmetry on the gauge presentation gives weighted l1 as the outer aggregation. Alternative route to l1 to L1-GS000-EDGEWISE-L1, with a different hypothesis set.

Checked slice (L1SignedPermutationGauge), two integer coordinates only: On two integer coordinates, for all integers x, y, and k and every coordinate swap and pair of coordinate signs, the aggregate |x| + |y| is unchanged by that signed permutation, equals |x| + |0| plus |0| + |y|, and after scaling both coordinates by k equals |k| times (|x| + |y|). The eight signed permutations send (1, 2) to (1, 2), (-1, 2), (1, -2), (-1, -2), (2, 1), (2, -1), (-2, 1), and (-2, -1), and these eight pairs are distinct, so equal images of (1, 2) force equal bit choices. For natural weights w1 and w2, w1 |x| + w2 |y| is unchanged by swapping the two coordinates for every integer pair if and only if w1 = w2, and in that case it equals w1 times (|x| + |y|). The weights 1 and 2 give 1 on (1, 0) and 2 on (0, 1). The pairs (3, 4) and (5, 0) both have squared length 25, and their aggregates are 7 and 5. A faithful, edge-additive, maximal bounded-linear symmetry on a general gauge presentation is not derived, and weighted l1 is not obtained as that symmetry outer aggregation. Route L1-R-GS001 from L1-OBSERVER-AXIOMS-H1-H5 stays GAP_NO_DERIVATION. The conditional norming package in gs001_maximal_symmetry_direction_independence_and_gauge_proportionality remains a hypothesis package.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-gs001-gauge-l1)

### L1-WDP-CH08-C01-REPLICA-L1

`PROVED_LEAN`

l1 appears when aggregation over independent replicas is required to be extensive. WDP 8.5 states that l2 is not excluded by this argument.

Finite replica additivity and degree-1 positive homogeneity mechanized over Q in WdpBatch5.lean; continuum Banach space characterizations remain outside finite scope.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-wdp-ch08-c01-replica-l1)

### L1-WDP-WITNESS-MASS

`DEFINITION`

A declared mass m: W -> R>=0 on witnesses gives finite additivity by construction. With positive total mass the normalized cell values are nonnegative and sum to one (P01); atom-mass uniqueness holds on finite Boolean algebras (O01). WDP 8.1: plurality or number is not derived from one cut. WDP-CH09-N01: a finite witness valuation is not chance, frequency, or the Born rule.

The mass is declared. No source read derives the mass from Phi1, Gamma2 or from the cochain window.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-wdp-witness-mass)

### L1-QM002-O022A-PHI1-QUOTIENT

`OPEN`

For a finite-dimensional repair packet with c = d0, Phi1([x]) equals the Banach-quotient norm of the cofiber shadow. The Lean statement named in the ledger is definitional, so the analytic identity is carried by the prose proof only. The unrestricted CODA-A bridge is refused / OPEN.

The identity Phi1([x]) = Banach-quotient norm is not in Lean (the source says its Lean statement is definitional). The cited Lean has the gauge-shift identity on one edge and additivity of an edge residual sum. The prose argument in the source paper has not been reviewed here.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-qm002-o022a-phi1-quotient)

### L1-FRAMEWORK-KKT-CERT

`PROVED_LEAN`

For integer lists of equal length: if a dual vector z is annihilated by every coboundary (z . (coboundary p') = 0 for all p'), satisfies the capacity bound |z_i| <= w_i, and closes the gap (sum w_i |r_i| = z . omega), then sum w_i |r_i| is a lower bound: sum w_i |r_i| <= sum w_i |(omega + coboundary(p'))_i| for every p'. The theorem does not assume that r is feasible (r = omega + coboundary(p) for some p); only a feasible r attains the minimum. Without feasibility the conclusion can hold for a non-feasible r: omega = [1], coboundary = 0, w = [1], z = [0], r = [0] meets every hypothesis, yet the only feasible residual is [1].

Stated over integer lists in fm/lean/Math/Imported/L1ObstructionFramework/LpGeneralCertificate.lean (general_finite_certificate_optimality). The real-vector version is weak LP duality and is not in Lean. The 3-step iterator in the same paper is REFUTED per its ledger.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-framework-kkt-cert)

### L1-CHAIN-D1D0-AXIOM

`ADMITTED_PRIMITIVE`

Flatness d1 o d0 = 0 of the cochain window is assumed in the l1 framework.

Whether the Genesis / WDP fragments derive flatness is for those fragments to say.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-chain-d1d0-axiom)

## L1_TO_L2

### L1-OPERATOR-LIFT-TRACE-EMBED-013

`COMPUTATIONALLY_CHECKED`

For integer lists v the diagonal trace norm equals sum |v_i| (trace_norm_eq_mass). Scaling by c != 0 keeps the normalized absolute weights and, for |c|>1, raises the mass. Reconstruction without an admitted mass returns failure. The real operator embedding is not constructed in Lean. C05: the trace embedding carries no physical state or quantum claim.

Lean states only that the diagonal trace norm of an integer list is the sum of absolute values (trace_norm_eq_mass). The scaling and reconstruction clauses are native checks; the Banach-space embedding, injectivity and fibre statements are not formalised.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-operator-lift-trace-embed-013)

### L1-RESIDUAL-SECTOR-WEIGHTS-DECLARED

`PROVED_LEAN`

Sectors are residual sectors with declared finite nonnegative masses mu(s), total M > 0. The carrier is the weight vector w. No derivation of w from the Phi1 / Gamma2 residual is given in the sources read: w is an input to QM_003, QM_012 and QM_020.

The general n-cycle, the weighted L1 form with declared masses, the sum-of-squares reading of Gamma2, and any selector other than these two length-4 holonomy checks stay open. The pairs (2, 0) and (0, 2) are one witness that a common coordinate sum does not fix the pair.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-residual-sector-weights-declared)

### L1-DENSITY-LIFT-SIGNED-SQRT-PUB009

`OPEN`

For an l1 residual v with mass M(v) > 0, psi(v)_i = sgn(v_i) sqrt(|v_i| / M(v)) gives the rank-one real projector rho(v) = psi psi^T, a real L2 lift. The alignment statistic Xi = (1/2) ||rho(h*) - rho(phi*)||_tr is strictly below 1 by complementary slackness. Xi depends on coordinate order and is undefined at zero residual. It does not derive QM.

The bound Xi < 1 is not in Lean. The cited Lean states only that a sum of squared differences of three integers is nonnegative and vanishes on a constant triple. The construction of psi(v) and rho(v) is a definition.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-density-lift-signed-sqrt-pub009)

### L1-QM020-THM1-DIRECT-NORMALIZATION

`PROVED_LEAN`

For a list w of rationals with nonzero total W, the normalized list P = w/W sums to one and normalizing P again returns P. For two lists w, w' with positive totals, P(w) = P(w') iff w' = c w for some rational c > 0. The ray criterion needs positive totals: with W < 0 the lists w and -w have the same normalization.

Stated over List Rat in BornRedundancy.lean (listSum_normalize, normalize_idempotent, ray_quotient_classification). The source version, which asks only for a nonzero total in the ray criterion, is false for negative totals and is not claimed.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-qm020-thm1-direct-normalization)

### L1-QM020-THM2A-L1-ADDITIVITY-DEFECT

`PROVED_LEAN`

For integers x and y, the l1 additivity defect D1(x, y) = |x| + |y| - |x + y| is zero iff x y >= 0, that is, iff x and y are not of strictly opposite sign.

Stated for integer scalars in BornRedundancy.lean (D1_zero_iff_same_sign, D1_zero_iff_mul_nonneg). The coordinatewise vector version follows by summing over coordinates and is not separately in Lean. The l^p statements for p > 1 are not in Lean. The source phrase 'for disjoint supports' is dropped: on disjoint supports the defect is always zero.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-qm020-thm2a-l1-additivity-defect)

### L1-QM020-THM2B-MINKOWSKI

`IMPORTED_ASSUMPTION`

Strict l^p (p>1) subadditivity for two nonzero vectors with disjoint supports follows from standard Minkowski / strict convexity. The paper cites it as standard analysis.

Real exponent p>1, a Minkowski comparison on real vectors, strict convexity, roots, and transport past this Nat square, cubic, and one disjoint pair stay outside the checked slice. A zero input is an equality case of the square expansion.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-qm020-thm2b-minkowski)

### L1-QM020-THM3-ROW-SPARSITY

`COMPUTATIONALLY_CHECKED`

A linear map that is descent-compatible (respects the l1 weight descent on a chosen sector basis, with phase rotation freedom) is monomial, i.e. strictly row-sparse. Lean covers the 2x2 real case.

Lean states the 2x2 integer case: a 2x2 matrix is descent-compatible iff each row has at most one nonzero entry (descent_compatible_iff_row_sparse). The n x n statement is not in Lean, and 'monomial' (invertible) needs an injectivity or column condition the statement omits.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-qm020-thm3-row-sparsity)

### L1-QM020-THM4-HILBERT-LIFT-REDUNDANCY

`PROVED_PROSE`

Given a supplied lift c with |c_i|^2 = w_i (for example c_i = sqrt(w_i) e^{i theta_i}), |c_i|^2 / sum |c|^2 = w_i / sum w. So the Born-form probability of the lift equals the l1 normalization, and the lift is redundant for probability. Existence of the lift requires square roots (not available over Q in general) and a complex structure.

The identity is the substitution |c_i|^2 = w_i in numerator and denominator, so it holds whenever sum w is nonzero. No cited Lean declaration states it: the cited Lean concerns a 2x2 discrete density with a two-outcome POVM and diagonal expectations on three sectors.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-qm020-thm4-hilbert-lift-redundancy)

### L1-QM020-THM5-PHASE-AVERAGED-SHADOW

`COMPUTATIONALLY_CHECKED`

Under a chosen Hilbert lift with independent Haar-uniform phases, E |<u, psi(theta)>|^2 = sum |u_gamma|^2 w_gamma. Worked replay w=(2,1,1) gives 37/16. Rust replaces Haar by a declared finite phase group (decided for n <= 3). The paper says it must not be upgraded without full Hilbert and Haar discharge.

Lean states the two-sector sign average ((a1+a2)^2 + (a1-a2)^2 + (-a1+a2)^2 + (-a1-a2)^2)/4 = a1^2 + a2^2 and the 2x2 diagonal pinching. Haar measure and independent continuous phases are not constructed; the worked value 37/16 is a native replay.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-qm020-thm5-phase-averaged-shadow)

### L1-QM020-THM6-P1-SCOPE-FENCE

`COMPUTATIONALLY_CHECKED`

Additive sector weights alone do not force the quadratic Born form. One exact example witnesses this: the normalized readouts P_p(c)_i = |c_i|^p / sum_j |c_j|^p for p = 2 and p = 4 are both nonnegative, normalized and additive over sets of outcomes; they agree at (1,0) and (1,1) and differ at (1,2), where P_2 = (1/5, 4/5) and P_4 = (1/17, 16/17). This is a scope statement checked by exact computation, not a Lean theorem.

Lean checks two numerical identities, 1^2 + 0^2 = 1^4 + 0^4 and (1^2 + 1^2)^2 != 1^4 + 1^4, which compare unnormalized sums only. Neither shows the normalized rules disagreeing: at (1,1) both normalized readouts are (1/2, 1/2). The disagreement at (1,2) is checked by exact computation (atlas/archive/finite_carriers_to_born/review_controls.rs), not in Lean. That the quartic rule is a normalized map with the same additive structure is a native check.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-qm020-thm6-p1-scope-fence)

### L1-QM020-THM6-P2-GLEASON

`IMPORTED_ASSUMPTION`

Born-quadratic uniqueness holds only under imported assumptions: finite additive weights, complex linear Hilbert representation, phase-blind positive descent map, orthogonal additivity, reversible lifted dynamics by linear isometries, interference as bilinear cross terms, projection-measure / frame-function structure. For dim >= 3 Gleason gives Tr(rho Pi); dim 2 needs a POVM variant. This is the Born-uniqueness firewall.

Gleason is cited, not proved here. GleasonTheorem.lean states it is NOT a proof of Gleason's theorem. native/src/campaigns/born_gleason.rs exists under finite_quantum_mechanics (accept dim3 / refuse dim2 / refuse real scalars per ledger; test names not checked).

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-qm020-thm6-p2-gleason)

### L1-QM020-THM7-REPRESENTATION-CAPACITY

`COMPUTATIONALLY_CHECKED`

The Hilbert lift is probability-redundant (Thm 4) but dynamics-capable: it can host interference and reversible linear dynamics that l1 weights alone cannot. This is a capacity statement about the representation, not a derivation that physical dynamics are linear or unitary.

Lean states one separation: two diagonal states with the same weights have the same plus/minus expectation at zero coherence and different ones at nonzero coherence c (qm020_thm7_representation_capacity). The capacity statement about reversible linear dynamics is not formalised.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-qm020-thm7-representation-capacity)

### L1-IMP-SQRT-FIELD

`IMPORTED_ASSUMPTION`

The lift c_i = sqrt(w_i) e^{i theta_i} needs a coefficient field with square roots of the weights. Over Q this fails in general; Rust exact_amplitudes returns None unless each normalized weight is a rational square.

Choice of coefficient field is not derived from carriers.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-imp-sqrt-field)

### L1-IMP-COMPLEX-FIELD

`PROVED_LEAN`

Under the imported R/C/H matrix-carrier restriction and the supplied same-family composite dimension multiplicativity K_d(nm) = K_d(n) K_d(m), K_d(n) = n + d binom(n,2), which follows from independent product preparations, factorized nondegenerate tests and (imported) local tomography, the parameter d = 2 is selected over the positive naturals (d = 0 also passes the bare equation but is not a carrier); the exact stand-in is Q(i). The real tag fails (a symmetric product-test-invisible witness over Q), the quaternionic tag fails by a dimension count, and the Gaussian-rational product span is proved for all finite index types. Not derived: local tomography, the carrier restriction (including exclusion of additional spin factors, direct sums and the exceptional algebra), or the completeness of the field. Earlier: Complex scalars as a field are declared, not derived. The finite stand-in is Q(i) / Z[i]; Z[i] is not a field (H007 gi_not_embedded).

Local tomography and the carrier restriction are not derived from primitive difference, and the operational form of local tomography is equivalent to it; no continuum completion is supplied by this selection. Next test: derive field-neutral independent product preparations, factorized tests and state separation from operational primitives by a noncircular principle, or exclude additional spin-factor alternatives.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-imp-complex-field)

### L1-IMP-U1-PHASES

`IMPORTED_ASSUMPTION`

U(1) phases (unit complex numbers) act on sector amplitudes. QM_122 shows a sign carrier suffices for some finite tasks and that excluding it needs an extra non-exponent-two condition. The selector for C / U(1) belongs to QM_028 / QM_062 (another segment).

See L1-U1-SELECTOR-OTHER-SEGMENT.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-imp-u1-phases)

### L1-IMP-HILBERT-INNER-PRODUCT

`CONDITIONAL`

A Hilbert inner product on the linearized carrier is admitted up to two laws of its quadratic readout: sector additivity on disjoint supports and transitive sector symmetry. Under these laws the form is unique up to a unit scale and equals the standard form of the Born carriers (dag/derivations/evidence/results/L1-IMP-HILBERT-INNER-PRODUCT/runs/20261021T013500Z_sector_form). H005 exhibits more than one admissible Gram form on the same carrier; its form diag(1,2) is a sector-additive form that violates the symmetry law, so the non-uniqueness is exactly the absence of that law.

Sector additivity of the quadratic readout (transcribed from edgewise l1 additivity) and transitive sector symmetry (node L1-IMP-SECTOR-SYMMETRY-LAW) are supplied as laws of the readout, not derived from primitives; the sector carrier, the scalar field and the quadratic shape of the readout remain imports. Without transitivity the diagonal is constant only on orbits.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-imp-hilbert-inner-product)

### L1-IMP-ORTHOGONAL-ADDITIVITY

`CONDITIONAL`

For a sector-additive rational coefficient matrix, the sum of each off-diagonal pair is zero and the quadratic readout equals the sum of the diagonal squares. Symmetry of the matrix is a further hypothesis before each off-diagonal entry is zero. On the 2 by 2 integer matrix with entries 1, 1, -1 and 1, the off-diagonal pair sums to 0, neither off-diagonal entry is 0, and for every integer pair a, b the quadratic form equals a*a + b*b, which equals the sum of the forms on (a, 0) and (0, b). Probability additive on arbitrary orthogonal frames, and projection measures, stay supplied.

The 2 by 2 matrix is one witness that a sector-additive form can keep a nonzero off-diagonal entry when the pair sums to zero. Frame additivity on arbitrary orthogonal frames, projection measures, and Gleason-type uniqueness stay supplied. Sector additivity of the quadratic readout on a general carrier remains the hypothesis transcribed from l1 additivity. AuthorityEffect: None.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-imp-orthogonal-additivity)

### L1-IMP-SECTOR-SYMMETRY-LAW

`IMPORTED_ASSUMPTION`

Transitive sector symmetry of the quadratic readout: relabelling sectors by any permutation in a set whose generated group acts transitively does not change the readout. This is the second law under which the inner product is selected up to scale; it is supplied, not derived from primitive difference, and sectors with distinguished labels would break it (then the diagonal is constant only on orbits).

No finite-theory primitive forces readout invariance under sector relabelling; H006 supplies the permutation envelope only. Deriving the law, or recording which sector labels are distinguished, is item 1 of the run next steps. The campaign module L1SectorSymmetry does not weaken the law: it takes invariance under a permutation set S as a hypothesis and shows that a symmetric, sector-additive readout has a diagonal that is constant on each orbit of the group generated by S (diag_const_on_orbit), with diag(1,2) on two sectors and diag(1,1,2) on three sectors as countermodels to a scalar form when S is not transitive. Transitivity of S is still the supplied law.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-imp-sector-symmetry-law)

### L1-IMP-HAAR-INDEPENDENT-PHASES

`IMPORTED_ASSUMPTION`

Phase averaging uses independent uniform (Haar) phases on each sector. The Rust implementation substitutes a declared finite phase group.

No measure-theoretic discharge; finite group stand-in only.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-imp-haar-independent-phases)

### L1-IMP-LINEAR-ISOMETRIC-DYNAMICS

`CONDITIONAL`

Derived part (dag/derivations/evidence/results/L1-IMP-LINEAR-ISOMETRIC-DYNAMICS/runs/20261021T190000Z_finite_wigner): on the exact Born carrier Q(i)^n with the inner product fixed up to scale by the sector-form run, every ray map preserving Born transition probabilities between rays is induced by a Q(i)-linear similarity (F^H F = d * 1, d > 0) or by conjugation followed by one; the map is invertible, so the dynamics is reversible and linear or antilinear, isometric up to the positive scale d, with no continuity hypothesis. The scale is a unit choice only when d is a norm from Q(i): the scale-3 countermodel F3 preserves transition probabilities yet is no unitary nor antiunitary ray map, so the imported form "reversible linear isometries" is strictly stronger than what the finite carrier supports; the finite statement is "reversible linear or antilinear similarities". Imported part: that the dynamics acts on the rays of the lift and preserves the Born transition probabilities (node L1-IMP-TRANSITION-PROBABILITY-LAW); the carrier, the scalar field Q(i) and the quadratic readout. QM_122 H003 still shows that deterministic report dynamics do not by themselves give reversibility, and H006 supplies the permutation envelope, now a special (unitary) case.

Transition-probability preservation of the ray dynamics is supplied as an operational law (node L1-IMP-TRANSITION-PROBABILITY-LAW), not derived from primitive difference; the carrier, the scalar field and the quadratic readout remain imports; the similarity scale is a norm from Q(i) only under an extra arithmetic condition, and continuous time remains the Stone gap. The earlier Lean references under lean4/quantum_mechanics/ are retained as source annotations.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-imp-linear-isometric-dynamics)

### L1-IMP-TRANSITION-PROBABILITY-LAW

`IMPORTED_ASSUMPTION`

Imported dynamical law: the evolution of rays preserves the Born probability of every transported rank-one effect in every state; conditional on this law the dynamics is a linear or conjugate-linear similarity. Campaign hypothesis map on Q(i)^n: a supplied linear lift with finite orthogonality calibration and a nonzero anchor preserves transition probabilities; fixed-frame statistics for all basis, real pair and imaginary pair probes in every nonzero state, together with nonvanishing, also suffice and fix every ray. On Q(i)^2, reversible ray dynamics can preserve norms, basis and real pair statistics, report-swap covariance and orthogonality while changing a transition probability from 9/10 to 1/10. A reversible linear subspace-lattice automorphism changes another probability from 1/2 to 1/5. The dynamical law remains supplied, not derived from primitive difference.

The sufficient packages add explicit structure: a Gaussian-rational linear lift plus finite zero-probability calibration, or nonvanishing plus all-state fixed-frame tomographic statistics. Neither package is a derivation from primitive difference or a strictly weaker replacement for the full law. Static Born readout, reversibility, report-swap covariance, norms, basis and real pair statistics and orthogonality are jointly insufficient in dimension two. Subspace order preservation without orthocomplement preservation is also insufficient. Arbitrary ray bijections in higher dimensions under orthogonality alone, affine positive-effect automorphisms and evolving measurement-frame covariance are not classified here.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-imp-transition-probability-law)

### L1-WDP-REALIFICATION-J

`DEFINITION`

R(A) = [[P,-Q],[Q,P]] is an injective real-linear multiplicative representation of complex matrices with J^2 = -I and Tr_R R(A) = 2 Re Tr_C A (Thm 1). A real matrix is in the image iff it commutes with J (Thm 2). States are sigma = R(rho)/2. J is declared.

Selection of J not derived (see L1-U1-SELECTOR-OTHER-SEGMENT). Lean for Thm 1/2 now exists (RealificationJ.lean). Positivity, states sigma = R(rho)/2 and the pair-model vs Mathlib complex-matrix identification are unpaid.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-wdp-realification-j)

### L1-QM121-LADDER-RUNGS-2-6

`COMPUTATIONALLY_CHECKED`

Ladder over QM_020 rung 1: diagonal density (2), channels as stochastic kernels (3), path-sum as matrix power (4), superposition phase content as quotient fiber U(1)^(|E_w|-1) (5), interference as non-l1 cross term (6). The ceiling of the ladder is the C/U(1) carrier, Born-quadratic uniqueness (Gleason) and the continuum / unitarity limit, all imported.

Lean checks fixed numerical instances of rungs 2 to 6 (one diagonal expectation, one diagonal matrix product, the Hadamard square, one cross-term inequality). The rungs as general statements are not in Lean; the ceiling imports stay imported.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-qm121-ladder-rungs-2-6)

### L1-QM122-PHASE-BLIND-FIBER-INTERFERENCE

`PROVED_LEAN`

Over Z[i] with the unnormalized two-sector Hadamard readout (|a+b|^2, |a-b|^2): for any nonzero Gaussian amplitudes a, b no function of the phase-blind weights (|a|^2, |b|^2) determines the readout on the product of the weight fibers (rotation by i or by -1 suffices); mixing doubles the total weight and the readout difference is 4 Re(a conj b); a zero first or zero second sector makes the readout descend. The source witnesses (1,1)/(1,-1) are instances. Complex Hilbert amplitudes, normalized or projective states, more than two sectors, other mixes and the link to the Vec GaussInt Bool declarations (H008/H010) are not covered.

Z[i] -> C embedding and the identification with the source H008/H010 declarations are not formalised; normalized/projective readout with n>=3 sectors and non-Hadamard unitary mixes are open.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-qm122-phase-blind-fiber-interference)

### L1-QM122-CIRCLE-SELECTOR-BOUNDARY

`COMPUTATIONALLY_CHECKED`

A sign carrier ({+1,-1}) suffices for the finite phase tasks tested (sign_carrier_suffices) and the circle is not forced: excluding the sign group needs an extra condition, and the circle itself stays imported.

Lean states, for the declared finite carriers, that the sign group fails the connectedness condition while the Gaussian units and the order-3 cyclic group meet it, and that two states with equal weights have different coherent readouts. That the circle is not forced is a statement about the absence of a derivation, recorded in the bottleneck rather than proved.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-qm122-circle-selector-boundary)

### L1-QM122-BORN-PAIRING-NONUNIQUE

`COMPUTATIONALLY_CHECKED`

A pairing exists (pairing_exists), a quartic rival to the quadratic pairing exists (quartic_rival), and uniqueness is not discharged (uniqueness_not_discharged, born_nonuniqueness_open). Under frame additivity the fourth power is excluded. Ordinary Gleason dimension is not matched by the two-label host (HilbertWalkGleason).

Lean exhibits the pairing on one state and an explicit quartic rival on one state (pairing_exists, quartic_rival), which settles the existence claims. Exclusion of the fourth power under frame additivity is not in the cited Lean. uniqueness_not_discharged and born_nonuniqueness_open evaluate a declared Boolean flag and carry no mathematical content.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-qm122-born-pairing-nonunique)

### L1-QM122-LEFTOVER-MNC-NOT-RECOVERED

`OPEN`

The finite Hilbert boundary from primitive difference does not recover ordinary M_n(C). Open: Gleason at n >= 3, CPTP, tensor uniqueness, circle, Python dual. Imports listed in section 7: complex scalars as a field, circle phases, Born uniqueness (Gleason), Hilbert tensor, CPTP, continuous time. HilbertWalkGleasonFinish gives a declared finish table, not a derivation.

This node records that no derivation of M_n(C) exists here; that is not a theorem. The cited Lean is a census of a declared Boolean table and Gaussian-integer norm identities. The listed imports stay imported.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-qm122-leftover-mnc-not-recovered)

### L1-U1-SELECTOR-OTHER-SEGMENT

`OPEN`

Pointer to QM_028 / QM_062 (owned by another segment): selection of C and U(1) from finite carriers is not established here. The only general fact proved in this repository for it is that the torsion of the unit Gaussian rationals {(x,y) in Q^2 : x^2+y^2=1} is exactly mu_4 (U1SelectorSegment.circle_torsion_iff), so every finite phase group inside Q(i) lies in mu_4; a general finite-field/ring classification, cyclotomic extensions, completion and continuity remain open. Separate modulo-7 result: On the integers modulo 7, with product (a, b) * (c, d) = (a*c - b*d, a*d + b*c), the pairs (x, y) with x*x + y*y = 1 are exactly the powers g^0 through g^7, in exponent order, for g = (2, 2): (1, 0), (2, 2), (0, 1), (5, 2), (6, 0), (5, 5), (0, 6) and (2, 5). The next power g^8 is (1, 0), and g^1 through g^7 all differ from (1, 0). The count 8 equals 7 + 1 and is not 4.

Selection of C and U(1) from finite carriers proper (finite fields/rings, cyclotomic extensions, completion, continuity) is not derived; the pointer target in QM_028 / QM_062 is unresolved. Only the explicit modulo-7 carrier and its stated operations are covered. The Nat subtraction encoding agrees with integer subtraction only on the bounded residue domain. Selection of C or U(1), general prime or ring classification, cyclotomic fields, completion and continuity remain open; the older Gaussian-rational torsion result is retained separately.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-u1-selector-other-segment)

### L1-QM020-C10-BRANCH-LOCALIZATION

`OPEN`

Branch-localization and many-worlds readings of the lifted phases are conjectures, not part of the QM_020 theorems.

Interpretive readings (branch localization, many worlds) are not formalised. The cited Lean has 2x2 pinching and sign identities, which bear on dephasing but not on the readings.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-qm020-c10-branch-localization)

### L1-QM003-C17-COMPOSABLE-FACTORIZATION

`COMPUTATIONALLY_CHECKED`

Diagonal Markov-composable channels factor through the residual density carrier (qm003_c17_diagonal_composable_factorization), while Hadamard off-diagonal coherence separates matrix composition from diagonal multiplication.

Lean states the 2x2 case: products of diagonal 2x2 integer matrices are diagonal with entrywise products, and the Hadamard matrix gives an explicit off-diagonal counterexample. General dimension and general Markov kernels are not in Lean.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#l1-qm003-c17-composable-factorization)

### GP-IMPORT-COMPLEX-FIELD

`IMPORTED_ASSUMPTION`

Complex numbers as a complete field. On the finite report host only Z[i] (Gaussian integers) is available: 1+i has no inverse, and a self-adjoint Gauss-integer matrix need not have a Gauss-integer eigenvalue.

The example rules out Gaussian-integer eigenpairs for this one matrix. A spectral theorem after extending scalars to a complete complex field, and a derivation or selection of that field from primitive difference, remain imported. This obstruction does not prove that completion or the complex numbers are uniquely necessary; the cyclotomic ring Z[zeta_n] remains a recorded discrete substitute.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#gp-import-complex-field)

### GP-IMPORT-CIRCLE-U1

`IMPORTED_ASSUMPTION`

The circle group U(1) as phase group. The leftover (1,1) vs (1,-1) is already seen over {+1,-1}, so it does not select the circle. Under the extra 'not of exponent two' the sign group is excluded; Gaussian units and a three-cycle meet the extra. The circle itself and continuity of a one-parameter phase group stay hypotheses.

The circle group U(1), a continuous one-parameter phase group, and a selector for that circle remain imported. The sign, Gaussian-integer pair and three-cycle examples neither construct U(1) nor rule it out.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#gp-import-circle-u1)

### GP-IMPORT-GLEASON

`IMPORTED_ASSUMPTION`

Uniqueness of the Born quadratic form at dimension n >= 3 needs Gleason-type hypotheses (noncontextuality, sigma-additivity, continuity). On the two-label host the dimension extra already fails; the weaker unit-effect contract has two disagreeing pairings (4 versus 1 on the false-indicator at amplitudes (2,1)).

Uniqueness of the Born quadratic form for dimension at least 3, under noncontextuality, sigma-additivity and continuity, stays imported. The two-label disagreements do not refute that uniqueness under those hypotheses. Quartic readout under scale-2 frame additivity stays outside this slice.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#gp-import-gleason)

### GP-IMPORT-TENSOR-PRODUCT

`IMPORTED_ASSUMPTION`

Hilbert tensor product as the unique way to combine systems. On Bool x Bool a bilinear integer-homogeneous Kronecker-normalized map equals the pointwise product; a weaker same-host combining interface has a rival (dump-the-right-report map).

The Hilbert-space tensor product is not derived as the unique way to combine systems. The agreement above uses additivity, integer homogeneity and the identity tag (i, j) on one Bool-by-Bool host. The dump-right map is a same-host rival whose tag collapses the second Boolean factor, so a weaker tag does not select the pointwise product. A second presented carrier and a physical composition rule stay imported (QM_122 7.1 item 1).

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#gp-import-tensor-product)

### GP-IMPORT-CPTP-CLASS

`IMPORTED_ASSUMPTION`

The class of completely positive trace-preserving maps. Collapse non-reversibility and failure of a same-basis isometry are not CPTP obstructions; exactly four reversible dilations of collapse exist under the declared convention that the ancilla starts at false.

The class of completely positive trace-preserving maps on a Hilbert space is not derived. Choi positivity, Kraus form and a Stinespring realization of that class stay imported. The Boolean collapse, the integer mass image and the four ancilla-false reversible dilations are one finite case. This mass image is a stochastic-kernel population shadow in the sense of QM_082, and it is not that channel class.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#gp-import-cptp-class)

### GP-IMPORT-CONTINUOUS-TIME

`IMPORTED_ASSUMPTION`

Continuous time, topology, a one-parameter unitary group and Stone's theorem. The two-state toggle has no report-level square root; after complex coefficients, interpolants exist at scale 4 and are not unique.

Continuous time, a topology, a one-parameter unitary group and Stone's theorem stay imported. The Boolean toggle and the two Gaussian-integer interpolants at scale 4 are one finite case. A rational Cayley transform and a hyperoctahedral residue stay outside this case.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#gp-import-continuous-time)

### GP-IMPORT-CONTINUUM-HILBERT

`IMPORTED_ASSUMPTION`

Transition from the finite presented carrier (integer weights, finite report labels) to a continuous infinite-dimensional Hilbert space. QM_122 section 6 refuses it; QM_020 demotion box fences it.

The transition from a finite presented carrier, with integer weights and finite report labels, to a continuous infinite-dimensional Hilbert space stays imported. Scalar-field selection, l2 uniformity, a verified topology, a Cauchy completion and the lift of bounded exact operators stay imported. The completion record sits at FQ-CONTINUUM-HILBERT-LIFT-CONSTRUCTION (runs 20261020T230000Z_completion and 20261021T003000Z_lift_steps). QM_122 section 6 refuses that transition, and the QM_020 demotion box fences it. The length-4 window and the finite power-of-four identity are one finite case.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#gp-import-continuum-hilbert)

### TFQ-0006

`OPEN`

The pass from L1 weights to a finite Hilbert carrier imports structure the finite papers do not derive: a square-root field, a complex field, U(1) phases, an inner product, orthogonal additivity, Haar-independent phases, and linear isometric dynamics. QM_020 states that it does not derive quantum mechanics. QM_122 recovers matrices over the Gaussian integers and leaves ordinary matrix algebras over the complex numbers unrecovered. Python, Rust, and Lean 4 must name each import and keep it imported. A finite matrix calculation is not a discharge of the import list.

List each imported structure the finite Hilbert lift still requires, and do not discharge them by naming quantum mechanics. Checked slice, status unchanged. Narrowed in Lean 4 and an independent Python verifier to three exact finite/algebraic components and non-discharge fences: (1) Gaussian-integer 2x2 matrix algebra recovery (QM_122 Pauli involutions and commutator sigmaX * sigmaY = i * sigmaZ, norm multiplicativity) and QM_122 / QM_020 C_4 cochain syndromes (gauss_int_norm_multiplicative, qm122_pauli_gaussian_integer_commutators_and_squares, qm122_and_qm020_cochain_syndrome_and_shadow_replay); (2) non-recovery of the square-root field ((2p + 1)^2 != 2q^2), complex division (unnormalized Hadamard squares to 2 * sigmaI != sigmaI with 2 * sigmaI non-invertible in M_2(Z[i])), and continuous U(1) phases (only 4 units in Z[i] vs. Pythagorean (3/5, 4/5) in Q[i]) (import_fence_sqrt_two_parity_obstruction, import_fence_gaussian_integers_not_a_field_hadamard_unnormalized, import_fence_gaussian_units_vs_u1_phases); and (3) L1 norm violation of the Jordan-von Neumann parallelogram law (8 != 4), orthogonal-additivity cross-term and sign-phase averaging, L1 stochastic vs. L2 isometric norm contraction, and the 7-field HilbertLiftImportLedger truth-table fence (import_fence_l1_norm_fails_parallelogram_law, import_fence_orthogonal_additivity_and_phase_averaging, import_fence_l1_stochastic_not_l2_isometry, seven_hilbert_lift_imports_audit_fence).

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0006)

### TFQ-0279

`SOURCE_RECORD`

The finite obligation is to keep a finite sector index and nonnegative weights whose total is positive, with no amplitude attached yet. qm_020_born_normalization_and_conditional_hilbert_lift.md calls that list the declared disjoint-additive observer datum and asks which normalized weight law follows. qm_003_residual_density_calculus_l1_l2_boundary.md records that absolute values plus normalization discard scale, signs, and orientation, so the density is a diagnostic of a chosen representative. AuthorityEffect is None. This node imports nothing: no square root, no complex scalars, and no inner product.

Retain finite nonnegative weights with positive total as the L1 datum and do not attach amplitudes.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0279)

### TFQ-0280

`SOURCE_RECORD`

qm_002_cofiber_to_banach_quotient_bridge.md, whose claim ledger is retired into the consolidated finite-QM ledger, keeps a finite repair map and equates repair distance with the quotient norm on the cokernel. The finite obligation is the distance identity on a finite-dimensional repair image, plus the separation that a zero distance means the residual is in that image. The same file records that coordinatewise absolute values do not descend to the quotient class: one class can hold two orthogonal diagonal diagnostics. AuthorityEffect is None.

Keep the finite quotient-norm identity separate from any density or Hilbert encoding.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0280)

### TFQ-0281

`SOURCE_RECORD`

qm_003_residual_density_calculus_l1_l2_boundary.md normalizes finite nonnegative residual masses with positive total into sector weights and places those weights on a diagonal matrix. The finite obligation is that diagonal presentation: nonnegative diagonal entries, trace one, and recovery of the weights by a declared basis measurement. The claim ledger types phase and sign data as not fixed by those weights. A pure-state projector with the same populations is a different object, and the stub says the two disagree in purity on a three-weight example. Imports: a declared representative, not a quotient invariant.

Normalize residual mass only on a declared representative and keep the diagonal report orientation-blind.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0281)

### TFQ-0282

`SOURCE_RECORD`

The redirect stub qm_004_general_obstruction_management_calculus.md keeps the diagonal presentation of a finite nonnegative mass ledger and the scale identification of ledgers that differ by a positive factor. The finite obligation is that identification: normalization forgets the unnormalized total, and stochastic updates stay on the diagonal in the declared basis. The same stub states that this bookkeeping does not derive complex amplitudes, coherence, Born uniqueness, or physical quantum dynamics.

Record scale-invariant diagonal weights without treating them as complex amplitudes or Born uniqueness.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0282)

### TFQ-0283

`SOURCE_RECORD`

qm_005_finite_quantum_packet_theorem_m2.md retains a finite state, effect, and probability triple and a linearized gauge complex on a matrix carrier, with trace cyclicity giving a vanishing composition of the two differentials. The finite obligation is the classifier split among exact repair, closed nonexact residual, and active closure failure, on declared data. The claim ledger states that complex Hilbert space, the Born rule, and CPTP dynamics enter as imported packet fields and are not derived in that note.

Treat Hilbert space, the Born rule, and CPTP maps as imports inside the finite matrix packet.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0283)

### TFQ-0284

`OPEN`

qm_006_quantum_realization_requires_finite_descent.md is a redirect that drops a survival-theorem package from the active stack and keeps one descent criterion: an update descends through an observation map only when equal observations stay equal after the update. The finite obligation is that criterion on a declared carrier, not a conjunction of replay, metric bounds, and terminal receipts. The stub records that two states agreeing on one effect can disagree after an admitted unitary on a second effect, so a representation that discards the distinction loses later predictions.

Keep the descent criterion and leave the physical repair-gap question open.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0284)

### TFQ-0285

`SOURCE_RECORD`

qm_007_quantum_realization_spine.md is a redirect stub absorbed into the qm_006 descent note. It retains historical claim identifiers and says no new theorems may be minted in that folder. The finite obligation is archival: a packaging merge does not upgrade claim status, Lean bindings, or AuthorityEffect. The companion ladder file qm_121_the_finite_qm_ingredient_ladder.md still points at a diagonal-density rung under an older QM_007 label, while the live diagonal note in this slice is qm_012. Readers must not treat the redirect as a Hilbert-lift result. AuthorityEffect stays None.

Do not upgrade QM_007 claim status, Lean bindings, or authority because the folder was redirected.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0285)

### TFQ-0286

`OPEN`

qm_008_finite_descent_to_gtfoc_projection.md labels itself a census, not a result. It maps how far named quantum ingredients descend toward the finite obstruction calculus and where each one stalls. The finite obligation is that map: record Derived, Imported, Conditional, or Open per ingredient, and do not turn the census into a uniqueness theorem. The file keeps, as an open conjecture, the idea that few versions of quantum mechanics descend all the way and no other way. It says that conjecture is deferred. Continuum surplus is handed to a later cut rather than constructed here. AuthorityEffect is None.

Keep the descent census as a status map and leave the uniqueness conjecture open.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0286)

### TFQ-0287

`SOURCE_RECORD`

qm_010_hilbert_space_cochains_qm_cohomology.md defines a four-side adapter whose quantum side is an imported finite realization: Hilbert carrier, states, effects, POVMs, Born pairing, channels, and phase data. The finite obligation is admission of a declared cochain, including the complex law that the image of the first differential sits in the kernel of the next, once that law is part of the declaration. The status box says the note does not derive quantum mechanics, Hilbert space, or Born uniqueness. The claim ledger leaves a Lean discharge of that image-in-kernel step open. Cohomology here diagnoses exactness.

Import the Hilbert side of the adapter and leave the cochain Lean discharge open.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0287)

### TFQ-0288

`SOURCE_RECORD`

qm_011_state_effect_pairing_audit.md audits declared finite state-effect packets against positivity, normalization, transport coherence, and local-to-global terminal agreement. The finite obligation is that graded check. The Born trace pairing is one imported registry row whose local replay can pass. The claim ledger states the load-bearing result as non-selection: the compatibility skeleton does not uniquely select Born over rival pairings. The paper's lead calls this a scope fence, not a Born or Hilbert derivation. Sealed authority stays a separate question. AuthorityEffect is None.

Grade declared pairings, import the Born row, and do not treat the audit as a selection of that row.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0288)

## FINITE_QM_CORE

### FQ-CARRIER-CONTRACT-V2

`DEFINITION`

Declared carrier: cyclotomic fields Q(zeta_n) with directed tower law (m | n gives Q(zeta_m) <= Q(zeta_n)), declared target conductor LCM 120 (distinct conductors 1,2,3,4,5,8,12; 23 targets), Born weights |psi_j|^2 in the real subfield Q(zeta_n)^+. The colimit Q^ab is named but not constructed; Kronecker-Weber is DECLARED.

Q^ab colimit not constructed; no proof that 120 is minimal; amplitude embedding for all 23 targets not verified.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-carrier-contract-v2)

### FQ-PRIMDIFF-QUOTIENT-KERNEL

`PROVED_LEAN`

For a supplied difference delta : A x A -> B with a supplied Zero predicate that is reflexive, symmetric and transitive on delta values, ZeroRel is an equivalence and the quotient ResidualQuotient exists; a finite presented carrier X -> Q has same-report iff equal reports (sameReport_iff). The Zero predicate and the report map are inputs.

Content is the quotient construction only; nothing here yields a field, norm or Hilbert structure.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-primdiff-quotient-kernel)

### FQ-POSITIVE-WEIGHTS-ADMITTED

`IMPORTED_ASSUMPTION`

Positive normalized L1 weights on preparations are additional carrier data; a bare distinction relation does not supply them. Every finite Bell/CHSH statement below takes them as given.

Derive positivity and normalization from native histories; this is the first derivation target the paper names (Source Notes s6 / s13.9).

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-positive-weights-admitted)

### FQ-DECLARED-QUANTUM-INTERFACE

`IMPORTED_ASSUMPTION`

Bundle of inputs every finite-QM result in this fragment consumes: scalar field (Q(i) or Q(zeta_n)), Hilbert/inner-product carrier, positive cone and effects, trace/Born pairing, tensor composition, declared channels, and (where used) a unitary step or time. Declared, not derived.

See FQ-PRIM-TO-QM-SELECTION-OPEN.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-declared-quantum-interface)

### FQ-PRIM-TO-QM-SELECTION-OPEN

`CONDITIONAL`

Primitive difference does not select the declared quantum model or readout. Direct packet-walk execution is an integration result: the complexes, Cayley parameter, cyclotomic weights, detector and squared-amplitude readout were supplied independently of the computed difference value.

Selection of a declared quantum model or readout from primitive difference stays open. Packet-walk execution, the complexes, the Cayley parameter, cyclotomic weights, the detector and a squared-amplitude readout are not this integer witness. Continuum M_n(C) and Gleason n>=3 remain external imports. The D2, D3, D2xD3, D3^2 and D3^3 counts and the gap d-1 < d^2-1 for d >= 2 stay outside this witness.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-prim-to-qm-selection-open)

### FQ-PHASE-FIBER-QUOTIENT

`PROVED_LEAN`

On Z[i]-valued report vectors the phase-blind weight |c_q|^2 is nonnegative and real; a global phase and (in the Lean example) a relative phase lie inside one phase-blind fiber; two vectors are zero-related under the phase-blind difference iff phasePD_zeroRel_iff. Fiber enumeration uses a declared finite unit group.

Not covered by the PFP review: Relate multi-report unit-group orbits to the intended quotient without identifying an orbit with the full norm fiber. A general finite-group action/quotient operad and coherence proof remain open.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-phase-fiber-quotient)

### FQ-PHASE-BLIND-DESCENT-ZERO-RETAINED

`COMPUTATIONALLY_CHECKED`

A matrix A descends through the phase-blind population report iff every row has at most one nonzero entry, provided the quotient retains the zero vector as a distinct output; without the retained zero point the claim is false on projective space (A = [[1,1],[1,1]]).

Lean states the 2x2 integer case (descent_compatible_iff_row_sparse). The n x n statement is not in Lean; the all-ones counterexample on projective space is a native check.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-phase-blind-descent-zero-retained)

### FQ-BORN-NORMALIZATION-REDUNDANCY

`PROVED_LEAN`

Normalization of the Born readout is idempotent and ray quotients are classified (normalize_idempotent, ray_quotient_classification) over the stated finite/rational domain; the normalization step is redundant after ray quotienting.

The cited declarations live in lean4/original_lean_20260809/qm_l010_01_born_redundancy.lean (2,215 lines, Mathlib.Tactic import); repo-level lean4/quantum_mechanics copy is Mathlib-free but this extraction did not run a build. Zenodo 20683775 needs the narrowing erratum.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-born-normalization-redundancy)

### FQ-INTERFERENCE-NONDESCENT

`PROVED_LEAN`

Hadamard-style mixing separates points of one phase-blind fiber: no function f satisfies readout = f o phaseBlind once mixing is applied (no_descent_through_fiber, mix_separates). Phase information is observable only after a non-diagonal operation.

The second (non-diagonal) context is admitted, not derived (QM-209 residual import).

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-interference-nondescent)

### FQ-SORKIN-READOUT-CLASS-QM208

`COMPUTATIONALLY_CHECKED`

Inside the phase-blind family alpha|c|^2 + beta|c|^4, third-order Sorkin I3 vanishes identically iff beta = 0; over Z[zeta_12] the I3 = 0 rational readout cone R_{A,B} is classified and Galois-invariance selects equal embedding weights alpha = beta. Does not hold outside the polynomial family.

Lean checks rational identities for the declared Z[zeta_12] readout family R_{A,B} (vanishing iff B = 0 on the two test vectors) and fixed positive minors. The full classification of the I3 = 0 cone and the Galois selection alpha = beta are not in Lean.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-sorkin-readout-class-qm208)

### FQ-POWER-RULE-P2-SELECTION

`COMPUTATIONALLY_CHECKED`

Within the declared positive-power family P_p(i) = |c_i|^p / sum_j |c_j|^p on two rational orthonormal contexts sharing a ray (psi = (1,1,0), (3,4,5) rotation), context-independence holds iff (3/5)^p + (4/5)^p = 1, whose unique positive solution is p = 2. Classifies the power family; not a Gleason theorem. Sorkin I3 does not separate p=1 from p=2 on nonnegative real amplitudes, where both vanish; on signed amplitudes I3 of |t| at (1,1,-1) is 2, so this non-selection holds only for nonnegative amplitudes.

The real equation (3/5)^p + (4/5)^p = 1 iff p = 2 is stated in lean4/PromptStructure.lean (power_real_unique). The step that context-independence on the declared pair of contexts is equivalent to this equation is checked natively for integer p = 1..8, not in Lean.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-power-rule-p2-selection)

### FQ-GLEASON-D2-RATIONAL-PLANE-OBSTRUCTION

`PROVED_LEAN`

On rational 2-vectors there is a binary-valued, scale-invariant frame function (additive on orthogonal frames) with no quadratic representation (no_quadratic_representation); in dimension 2 the Gleason dimension condition fails.

Says nothing for d >= 3.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-gleason-d2-rational-plane-obstruction)

### FQ-CABELLO-NO-INTEGER-FRAME

`PROVED_LEAN`

The 18 Cabello integer rays with 9 orthogonal tetrads admit no Int-valued 0/1-type frame assignment (odd count 9 = 2k has no solution: cabello_parity_obstruction); frame additivity and bounded nonnegativity do not force PSD (frame_function_additivity_not_force_psd).

Scope is the integer/real-symmetric Cabello system, not arbitrary complex-Hermitian matrices.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-cabello-no-integer-frame)

### FQ-CABELLO-FRAME-POLYTOPE-146

`COMPUTATIONALLY_CHECKED`

Reviewed scope: Independently exhaustive exact basis computations and every actual finite matrix witness, with a separate literal integer-list kernel certificate; the general real-polytope completeness bridge remains open.

Unmet after the PFP review: A formal Lean theorem identifying the entire real polytope vertex set, a general real spectral/PSD transport theorem, or positivity from finite frame additivity. The broader source statement is kept in pfp_review.prior_statement.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-cabello-frame-polytope-146)

### FQ-GAP-BORN-UNIQUENESS-GLEASON

`CONDITIONAL`

Born uniqueness of the quadratic form needs imported Hilbert space, projection lattices and Gleason-type assumptions, with dimension n >= 3; Gleason frame additivity at n >= 3 is verified only over orthogonal frames of specific finite ray sets. The three-label cardinality surrogate (3 <= |Q|) is false on Bool; the unit-effect contract already has two disagreeing pairings.

The carrier (rational symmetric or Gaussian-rational Hermitian matrices with the Hermitian-form preorder) and effect additivity are supplied, not derived from primitives; the Gaussian-rational Hermitian case is kernel-checked in run 20261020T224000Z_gaussian_hermitian_carrier (BornGaussRat, BornHermitianCarrier with complex Cauchy-Schwarz and real-part trace representation, BornHermitianPsdDecomposition, BornHermitianTraceRepresentation: unique Hermitian rational-PSD trace-one rho with v(E) = re trace(rho E); exact twins code/rust/src/qm/born_hermitian_valuation.rs, code/rust/src/qm/born_hermitian_valuation.rs). Open: the operational justification of effect additivity and the projection-only frame-function route at n >= 3; on rational rays the frame-function route is obstructed by the parity countermodel. Finite rational frame obstructions (Cabello 18-9, d=2 plane, d=3 rotated frame eliminating the quartic rival) remain mechanized. Gaussian-rational frame functions (Run F API run 20261022T193631Z, receipt dag/research/run_f_gleason_run2_lean_replay.json): over Q(i)^3 a frame function on nonzero vectors is constant on rays (frameFunction_smul); and a frame function whose value on every Gaussian-integer vector with not all of a+b, c+d, e+g even depends only on ((a+b) mod 2, (c+d) mod 2, (e+g) mod 2) has the value 1/3 on all of those vectors (parity_class_function_is_third). That excludes only this (1+i)-parity-class ansatz: other parity-type constructions (for example residues modulo 2 in Z[i]) are not covered, the identification of the class with (1+i)-divisibility is not formalised, and the 1/3 is not stated outside those vectors. Campaign run (receipt dag/derivations/evidence/lean_receipts/campaign_fq-gap-born-uniqueness-gleason-rays_lean_replay.json): over Q^3 the mod-4 function exotic(v) = (1 + sgn v)/3 on integer vectors not all even is a frame function on all rational rays, takes the values 0, 1/3, 2/3, and is not quadratic (BornRationalRayObstruction: exotic_frame_function, exotic_not_quadratic), so on the rational carrier frame additivity on all orthogonal triples does not select the Born form even among nonnegative frame functions; and over Q(i)^3 a frame function that is a residue-modulo-2 class function on (1+i)-primitive Gaussian-integer vectors is 1/3 there (BornGaussianMod2ClassRigidity: mod2_class_function_is_third, 56 explicit frames). In FQ-GLEASON-QI3-FRAME-FUNCTIONS (BornGaussianRationalNoColouring, BornGaussianRationalExtensionObstruction, BornGaussianTomographyReduction): no {0,1}-valued frame function exists on Q(i)^3; the exotic Q^3 frame function has no signed extension to Q(i)^3; nine-ray Hermitian tomography reconstructs a unique trace-1 Hermitian form; the explicit 3-adic and 7-adic bounded zero-weight residuals s3 and s7 and {0, 1/3, 2/3}-valued nonnegative frame functions exoticQi3 = (1 + s3)/3 and exoticQi7 = (1 + s7)/3 refute unregularized signed and nonnegative quadratic rigidity on Q(i)^3 and span a 2D linearly independent residual subspace combResidual37 c3 c7; the uniform prime-indexed inert residual family sp p (with InertPrimeSpec p, p = 11 instance sp11, 3D subspace combResidual3_7_11, and finite m-prime InertPrimeResidualSystem m, supplied as a hypothesis and instantiated in Lean only for m = 2) is kernel-checked and jointly eliminated by archimedean continuity at tomo_e1, by extension to Q(i, sqrt(p))^3 only when each extension is additionally assumed to vanish on supplied orthogonal partner frames, or by operator-space projector linearity (quadratic_rigidity_iff_factorsThroughRayProjLinear); Subsection 9F formalizes planar frame-rotation identities, the orthogonal parallelogram law SatisfiesOrthoParallelogramZero (refuted on s3, s7, sp11 and eliminating all coordinate-sign-symmetric zero-weight residuals), Piron's meridian-descent inequality and dense Pythagorean rational circle step (exists_pironStep_within_delta), and the nonnegativity/continuity bridge (nonneg_continuous_rigidity_iff_continuous_bounded_zero_residual); and Subsection 9G formalizes two-step Piron tangent algebra (eqTangentStep_comp_of_x_zero, eqTangentStep_cancel_of_x_zero), Kelvin-inverted meridian duality (meridian_kelvin_complement_of_pole_one), outward and inward radial monotonicity (piron_radial_scale_le_of_pole_one, piron_radial_inv_scale_ge_of_pole_one), the exact two-sided Piron-Pythagorean sandwich squeeze (pythagEqRot_sandwich_of_pole_one, pythagEqRot_archimedean_squeeze_of_pole_one), and equatorial-invariance vs. orthogonal parallelogram separation (sp_e1_add_pythagEqRot_eq, orthoParallelogram_at_e1_iff_zero_of_pythagEqRot_one_invariant). Across the nine-module Gleason audit (dag/derivations/evidence/lean_receipts/gleason_lean_audit.json, 1078 declarations in BornGaussianParallelogramRigidity, GleasonRealSphere, GleasonComplexSphere, GleasonGaussianBridge, GleasonBornCompletion, BornGaussianFiniteModel, GleasonContinuumShadow, GleasonContinuumDevelopment, ContinuumDerivationSpine), BornGaussianFiniteModel formalizes the rank-1 EffectValuation bridge (effectValuation_rankOne_eq_quadRay, no_effectValuation_induces_exoticQi3, no_effectValuation_induces_sp), the 108-frame pairwise-orthogonal Kochen-Specker scenario ksFiniteScenario over the 49 box rays and their frame completions (no_zero_one_scenarioValuation_ksFiniteScenario, ksFiniteScenario_admits_exoticQi3, tfq0307_operational_noncontextuality_four_tier_bridge), and the five-way signed residual equivalence (tfq1057_signed_residual_five_way_equivalence); GleasonContinuumShadow and GleasonContinuumDevelopment formalize the constructive Rayleigh modulus (isUniformlyRayContinuous_quadRay_constructive), d=2 non-quadratic frame counterexamples (dim2AxisCounterexample_not_quadratic, dim2_projection_measure_obstruction), d >= 3 three-dimensional subspace restriction and overlap compatibility (isFrameFunctionC_restrict3D_of_basis, compat_submatrix3D_overlap, gleason_subspace3D_of_continuousD, pure_state_nonneg_gleason_subspace3D), and l^2(N) basis escape without tightness (basisEscapeState_escapes_to_zero_without_tightness); and ContinuumDerivationSpine packages the d >= 3 continuum Kochen-Specker refutation and five-node Gleason/Born spine synthesis (no_zero_one_continuum_frameFunctionD, continuum_tfq0307_operational_born_synthesis, five_node_gleason_and_born_spine_synthesis). Operational justification of effect additivity or projector linearity from pre-quantum finite rules and unconditional vanishing of all archimedean-continuous bounded zero-weight residuals on Q(i)^3 (TFQ-1057) remain open.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-gap-born-uniqueness-gleason)

### FQ-GAP-TENSOR-UNIQUENESS

`CONDITIONAL`

General finite-dimensional quantum composition follows from supplied local complex QM, independent preparation and testing, local tomography, local unitaries, and a fully calibrated reversible controlled shift. The state and generated effect cones are PSD; full effect and POVM availability has explicit saturation assumptions. Primitive difference has not supplied these operational premises. On integer coefficients, every 2 by 2 outer product of two vectors has determinant 0, and the matrix with entries 1, 0, 0 and 1 has determinant 1, so that matrix is not an outer product of two integer vectors.

The state and measurement corollaries are verified under their stated operational hypotheses. Deriving local complex QM, tomography, calibrated reversible interactions and both saturation assumptions from primitive difference remains conditional. The integer determinant split separates the matrix with entries 1, 0, 0 and 1 from the outer products of integer vectors. It does not select a tensor product, compare state or effect cones, or discharge the operational premises. AuthorityEffect: None.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-gap-tensor-uniqueness)

### FQ-OPERATIONAL-LOCAL-TOMOGRAPHY

`IMPORTED_ASSUMPTION`

Under calibration, a nonzero observation and descent of an admitted operation family, irreducibility of that family on the global state space forces injectivity of the observation (Schur-type; tomography_of_irreducible, calibrated_tomography). The existence of such a family is equivalent to local tomography, so this re-expresses rather than derives local tomography. Converse (OperationalFilterFamily): for a calibrated observation, irreducibility of the lifted coordinate (product-test) resets, and descent of all visibly normalized global resets, are each equivalent to local tomography (product_resets_irreducible_iff, global_reset_descent_iff_tomography). Under explicit closure rules (sequential admission, generating cone, preparability of all normalized states, bounded globally separating admitted effects) test-then-prepare resets are constructed as a positive, subnormalized, irreducible family (normalized_reset_family); this construction does not discharge the descent premise non-circularly. With the same-family dimension law K(d,n) = n + d binom(n,2), d > 0, local tomography selects d = 2 (OperationalFieldSelection.selected_parameter). The classical doubled-pair control satisfies calibration, factorization and descent yet violates irreducibility and tomography. Narrowest claim of the filter-family run: Under explicit closure rules (sequential admission, generating cone, preparability of all normalized states, bounded globally separating admitted effects), test-then-prepare resets form a positive, subnormalized, irreducible family. For a calibrated observation, irreducibility of the lifted coordinate resets, and descent of all visibly normalized global resets, are each equivalent to local tomography. So resets cannot non-circularly discharge the descent-plus-irreducibility premise of OperationalTomography.

Under calibration, a nonzero observation and descent of an admitted operation family, irreducibility of that family on the global state space forces injectivity (Schur-type). The existence of such a family is equivalent to local tomography, so this re-expresses rather than derives local tomography. A noncircular operational principle excluding hidden sectors is open; general tensor-cone uniqueness and operational classification remain open (FQ-GAP-TENSOR-UNIQUENESS). Does not support: A derivation of local tomography from primitive difference or from weaker operational premises; a noncircular principle excluding hidden sectors; tensor-cone uniqueness; physical availability of the constructed resets in any particular operational theory.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-operational-local-tomography)

### FQ-TRACE-NORM-FROM-CPTP-MONOTONICITY

`PROVED_LEAN`

If norms N_n on Herm_0(n,C) satisfy N_m(Phi(X)) <= N_n(X) for every CPTP map Phi : M_n(C) -> M_m(C), then there is one c > 0 with N_n = c ||.||_1 on every nonzero space. Holds on the full stated channel and matrix domain; not a selection of that domain from primitive difference.

In Lean for every dimension and every channel given in Kraus (operator-sum) form: lean4/TraceNormCptpMonotone.lean::TraceNormCptpMonotone.traceNorm_of_cptp_monotone, built with zero sorry and only propext, Classical.choice and Quot.sound (receipt dag/derivations/evidence/lean_receipts/campaign_fq-trace-norm-from-cptp-monotonicity_lean_replay.json). Kraus-form maps are shown trace preserving, Hermiticity preserving and completely positive in the module, so the hypothesis quantified over them is implied by the hypothesis over the full CPTP class. Not formalized and not needed: the converse Choi-Kraus statement that every CPTP map has a Kraus form. The trace norm is defined as the sum of the absolute values of the Mathlib eigenvalues of a Hermitian matrix.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-trace-norm-from-cptp-monotonicity)

### FQ-TRACE-ZERO-DUALITY-K23

`COMPUTATIONALLY_CHECKED`

Reviewed scope: Actual diagonal K23 primal/dual arrays have equal objectives6 and9/2 at unit defect scale, with correct polar balls and divergence. Native certificates bind each edge and potential. Lean checks scalar-shift invariance under a trace-zero hypothesis and the exact objective arithmetic.

Unmet after the PFP review: Transport the explicit matrix/graph certificates to a full Lean matrix-norm duality/LP theorem. No scalar4/12 substitution, no general strong-duality theorem, and no publication correction is inferred from these local certificates. The broader source statement is kept in pfp_review.prior_statement.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-trace-zero-duality-k23)

### FQ-BELL-CLASSICAL-JOINT-EXTENSION

`PROVED_LEAN`

If four binary response variables A0,A1,B0,B1 in {-1,+1} share one positive normalized joint law, every deterministic assignment has S in {-2,2} and |S| <= 2 by convexity. The integer-scale separator/CHSH equivalence and the scaled facet bounds for Nat-weighted binary-assignment lists are formal, and finite exact native certificates cover the saved rational cases. The full formal rational Fine converse (a common joint law exists exactly when the CHSH family holds) remains open, and physical conclusions additionally need locality and setting independence.

Formalize the rational Fine converse: existence of a common positive joint law versus satisfaction of the CHSH family over the rationals.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-bell-classical-joint-extension)

### FQ-BELL-RATIONAL-VIOLATION-14-5

`COMPUTATIONALLY_CHECKED`

A rational density matrix with (3,4,5)-triangle observables has S_CHSH = 14/5 > 2 while the four pair distributions have full support and admit no positive common joint law (full-support Bell tables require positivity, not support alone).

Lean checks the scaled value 5 S = 14 and that no deterministic mixture with integer weights summing to 25 reaches the quantum value. A joint law with arbitrary rational weights, and the full-support claim, are native checks, not Lean.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-bell-rational-violation-14-5)

### FQ-TSIRELSON-SOS-Q-SQRT2

`COMPUTATIONALLY_CHECKED`

On the declared bipartite carrier with A0=Z, A1=X, B0=(Z+X)/sqrt2, B1=(Z-X)/sqrt2 and |Phi+>, the CHSH operator satisfies two exact SOS inequalities and attains 2sqrt2; the witness lives in the real field Q(sqrt2) and is static, so complex U(1) phase and continuous time are not needed. Lean: unit-norm-squared-4 vectors over Z[sqrt2] with scaled CHSH sum 8.

Lean exhibits four vectors over Z[sqrt2] with squared norm 4 whose scaled CHSH sum is 8 sqrt2 (q2_tsirelson_attainment). The two SOS operator inequalities are native exact checks, not Lean.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-tsirelson-sos-q-sqrt2)

### FQ-CONTEXTUALITY-CECH-F2

`PROVED_LEAN`

Over F2 the cochain complex of a finite measurement scenario satisfies d1 d0 = 0. The Cabello scenario X1 has no global section. No +/-1 assignment of the Mermin-Peres square has all row products +1 and column products +1, +1, -1.

In Lean: d1 d0 = 0 for every finite scenario (differential_squares_to_zero), no global section for the Cabello scenario X1 (x1_has_no_global_section), and the Mermin-Peres parity contradiction (mermin_peres_parity_obstruction). The Peres-Mermin incidence rank 8 is a native exact computation and is not part of this statement.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-contextuality-cech-f2)

### FQ-GAP-U1-CIRCLE

`CONDITIONAL`

The circle group U(1) is not constructed on the finite host; continuity of a one-parameter phase group remains a hypothesis. In Q(i), u=(3+4i)/5 has no square root and n -> u^n is injective, so no homomorphism (Q,+) -> U(1)(Q(i)) sends 1 to u.

Still open: the circle group U(1) on the finite host and continuity of a one-parameter phase group. Injectivity of n mapped to u^n for u = (3+4i)/5 and the absence of a homomorphism from (Q, +) into U(1)(Q(i)) sending 1 to u are kernel-checked in the superseding run (u345IntPow_injective, no_rat_add_to_rat_circle_hom_u345). Projective Cayley, the 5-adic half-angle, mod-5 Gaussian powers, Q/Z torsion, the quadratic sqrt(5) tower, Chebyshev and Taylor approximations, 4D Hermitian Born traces, and discrete Cayley steps stay outside this integer witness. Compact continuous R/Z remains an external completion.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-gap-u1-circle)

### FQ-GAP-CONTINUUM-HILBERT-LIFT

`CONDITIONAL`

The transition from the finite presented carrier (integer weights, finite report labels) to a continuous infinite-dimensional Hilbert space is not constructed in any source; QM_122 s6 refuses it. M_n(Z[i]) is recovered for finite report sets but is not M_n(C): Z[i] is not a field and a self-adjoint Gaussian-integer matrix need not have a Gaussian-integer eigenvalue (GAP-F001-S000-009). Construction half (split 2026-10-21): FQ-CONTINUUM-HILBERT-LIFT-CONSTRUCTION records the completion once the scalar field and the l2 uniformity are supplied; this node keeps the selection of those two hypotheses, which no source derives.

Campaign integer slice: no integer a satisfies 2 * a = 1; for every integer t, 4 * (t * t - t - 1) + 5 = (2 * t - 1) * (2 * t - 1); no integer square equals 5; and t * t - t - 1 is not 0. Scalar-field selection, l2 uniformity, the completion, a Gaussian-integer eigenvalue and the matrix stay open. What remains at this node is the selection of the scalar field (R or C) and of the l2 uniformity from finite-theory primitives, which no source derives; the construction, the identification with l2(N, k), the intrinsic-uniformity completion and the lifting of bounded exact operators are recorded at FQ-CONTINUUM-HILBERT-LIFT-CONSTRUCTION; dynamics and generators remain at FQ-GAP-STONE-CONTINUOUS-TIME. Z[i] non-field obstruction and discriminant-5 spectral exit from Q(i) remain mechanized.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-gap-continuum-hilbert-lift)

### FQ-CONTINUUM-HILBERT-LIFT-CONSTRUCTION

`PROVED_LEAN`

With the scalar field k in {R, C} and the l2 uniformity supplied as named hypotheses: the exact finite carriers Fin n -> Q form a tower under zero padding whose directed union N ->0 Q is exhausted by the finite stages; the Hausdorff completion of N ->0 k is a complete inner product space into which the exact carrier embeds inner-product-preservingly, injectively and padding-compatibly (lift, liftFin); a sequence of exact vectors is Cauchy in the lift exactly when it is rational-l2-Cauchy, and every such sequence converges; over R the exact carrier is dense, continuous maps out of the lift are determined on exact vectors, and the lift is strictly larger than the carrier; over C the Gaussian-rational pairs a + ib are dense with the exact inner-product identity; the completion of the exact carrier under its intrinsic rational uniformity (the infimum of the rational sqdist-ball filters) is uniformly isomorphic to the real lift; the lift is linearly isometric to l2(N, k) with exact vectors as their coordinate sequences; over R only, every Q-linear map of the exact carrier with a rational quadratic bound C lifts to a continuous R-linear operator on the real lift of norm at most sqrt(C), unique among continuous maps of the real lift that agree with it on exact vectors (the shift lifts to an isometry), and the Q-linear coordinate-sum functional admits no continuous real extension. The operator lift is not proved over C, and uniqueness among arbitrary continuous maps fails there (conjugation is not C-linear, so this does not refute uniqueness among continuous C-linear operators): the identity and coordinatewise conjugation of the complex lift are both continuous, agree on every exact vector, and differ at i e0.

Both hypotheses are supplied; their selection from finite-theory primitives is the content of FQ-GAP-CONTINUUM-HILBERT-LIFT. Dynamics and generators are not lifted (FQ-GAP-STONE-CONTINUOUS-TIME); the bound C on an exact operator is a hypothesis.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-continuum-hilbert-lift-construction)

### FQ-ENTROPY-DICHOTOMY-BAKER

`PROVED_LEAN`

For an algebraic spectrum, von Neumann entropy is zero iff the state is pure (entropy_zero_iff_pure) and positive for mixed spectra (mixed_entropy_positive); transcendence of mixed entropy follows from the Baker hypothesis supplied as a hypothesis. Rust gives exact rational spectra and cited-anchor rational interval enclosures with integer Renyi power sums.

None (algebraic purity dichotomy, Renyi-2 purity deficit, and C750 prime-reduction linear form separation from the imported Baker transcendence axiom mechanized in fq_embedding_relativity_and_entropy_baker_dichotomy_closure and fq_entropy_renyi_purity_dichotomy_and_qm122_six_import_drop_one_census).

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-entropy-dichotomy-baker)

### FQ-GAP-CUSTODY-AND-RECEIPTS

`OPEN`

Receipt and custody items: 48 (ledger) vs 24 (GAP-FQM-002 text) untyped claim rows; GAP-FQM-017 QM_208-211 claim maps point at nonexistent *_lib libraries (tautology tests); GAP-FQM-019 eight claims need a Mathlib build to promote; GAP-FQM-020 QM_122 axiom report covers 22 of 53 files and hides a Classical.choice dependency (H019.basisGen8_eval_pos); GAP-FQM-022 QM_122 provenance cites nonexistent sources; QM_020 and QM_080 are published (Zenodo) and not free to rewrite; README states the code-companion --check fails on the current tree.

Not run here: a recount of the ledger rows behind the numeral 48, a check that the GAP-FQM-002 text says 24, a search for the QM_208-211 libraries, the eight Mathlib claims of GAP-FQM-019, the Classical.choice dependency named H019.basisGen8_eval_pos, the GAP-FQM-022 provenance pointers, the Zenodo status of QM_020 and QM_080, and the README code-companion check. A stale receipt over H000..H018 coexists with Lean headers that say Candidate only. The three Nat identities do not discharge that inventory.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-gap-custody-and-receipts)

### FQ-GAP-CORPUS-REWRITE

`OPEN`

The whole-program QM rewrite is not complete; the consolidation narrows its scope without discharging it.

Complete or retire the rewrite; no derivation content.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-gap-corpus-rewrite)

### FQ-GAP-C500-ORIGINAL-TARGETS

`OPEN`

For each of ten C500 blocks the original target contract remains open; closure is recorded only for a scoped statement backed by evidence files (open or invalid bet clauses listed per block, e.g. M2, M5, M7, J1, J2 in Block 10).

Not run here: a fresh reading of each original target contract, the evidence files named beside the ten blocks, and any claim that a scoped receipt discharges a block. The gap-register titles say the original contracts remain open. These counts of register names do not discharge a block.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-gap-c500-original-targets)

### GP-FIN-GAUSS-MATRIX-ALGEBRA

`PROVED_LEAN`

Over Gauss-integer coefficients and a finite enumerated report set Q (|Q| = n), every additive homogeneous endomorphism is left multiplication by a unique n x n Gauss-integer matrix; product is composition and conjugate transpose is the adjoint of the admitted pairing. This is M_n(Z[i]), not M_n(C).

Scoped recovery only; spectral theorem, completeness, CPTP, unique tensor, circle, continuous time remain separate imports.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#gp-fin-gauss-matrix-algebra)

### GP-DROP-ONE-CENSUS

`PROVED_LEAN`

Eight extras (field C, spectral theorem, Gleason at n>=3, CPTP, tensor uniqueness, circle group, continuous time, Python dual) are listed with no duplicates; field C, spectral and continuous time are classified lost on this host with obstruction evidence; necessity of the others is OPEN. A census, not a necessity theorem.

Necessity of Gleason, CPTP, tensor uniqueness and circle: OPEN.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#gp-drop-one-census)

### FQ-GLEASON-QI3-FRAME-FUNCTIONS

`REFUTED`

Let V = Q(i)^3 with the standard Hermitian form. Decide whether every function f from the nonzero vectors of V to Q with f(u) + f(v) + f(w) = 1 for every orthogonal triple of nonzero vectors has the form f(v) = <v, rho v>/<v, v> for a Hermitian trace-one 3 x 3 matrix rho over Q(i), or exhibit one that does not; state separately the signed, nonnegative and {0,1}-valued variants, and whether the non-quadratic Q^3 frame function extends to Q(i)^3.

The stated unrestricted decision problem has negative answers to quadratic rigidity even for nonnegative frame functions, to existence of a zero-one frame function, and to extension of the specified exotic Q^3 example. REFUTED labels the unrestricted quadratic-rigidity assertion, not the validity of the counterexample theorems. Uniform prime-indexed residuals sp p under InertPrimeSpec p are already formalized; arbitrary finite systems retain their stated InertPrimeResidualSystem hypotheses. The separate pointwise-continuity question is TFQ-1057; the proved uniform-continuity implication is TFQ-1056. These do not close the broader operational Born-uniqueness target TFQ-0307.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-gleason-qi3-frame-functions)

### FQ-GLEASON-QI3-UNIFORM-RAY-CONTINUITY

`CONDITIONAL`

Let f : GVec -> Q be a signed frame function on Q(i)^3 (IsFrameFunction f: f(u) + f(v) + f(w) = 1 for every triple of nonzero pairwise orthogonal vectors; no sign condition). Suppose f is uniformly continuous on rays (IsUniformlyRayContinuous f): for every rational epsilon > 0 there is a rational delta > 0 such that |f(u) - f(v)| < epsilon whenever u, v are nonzero and raySinSq u v = 1 - |<u,v>|^2/(<u,u><v,v>) < delta, where raySinSq is a squared ray distance (phase and scale invariant) whose square root is the corresponding metric on rays. Then f(v) = quadRay (tomographyForm f) v = <v, rho v>/<v, v> for every nonzero v, with rho the Hermitian trace-one matrix reconstructed from the nine tomography rays. The nonnegative version (IsNonnegFrameFunction f) is the special case of a nonnegative f.

Uniform ray continuity remains a declared hypothesis. Pointwise-to-uniform for rational frame functions is TFQ-1057, with signed and nonnegative cases separate. A finite instrument at one tolerance supplies only one epsilon-delta pair. General uniform continuity of quadRay and the packaged unique complex PSD trace-one extension are kernel-checked in FQ-BORN-QI3-CONTINUUM-COMPLETION, which is CONDITIONAL on the same declared input. TFQ-1055 asks about unrestricted frame functions and its unrestricted assertion is REFUTED; TFQ-0307 remains CONDITIONAL.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-gleason-qi3-uniform-ray-continuity)

### FQ-GLEASON-QI3-POINTWISE-TO-UNIFORM

`OPEN`

Let f : GVec -> Q be a frame function on Q(i)^3 (IsFrameFunction f). Decide whether Archimedean continuity of f at every nonzero vector (IsArchimedeanContinuousEverywhere f: pointwise epsilon-delta continuity in the Euclidean squared distance distSqVec) implies uniform continuity on rays (IsUniformlyRayContinuous f: one rational delta per rational epsilon in the squared ray distance raySinSq). State separately the signed version (all frame functions) and the nonnegative version (IsNonnegFrameFunction f) needed for probability-valued Born reconstruction; the signed version implies the nonnegative one.

The five-way equivalence (tfq1057_signed_residual_five_way_equivalence) reduces pointwise-to-uniform rigidity on Q(i)^3 to discharging HasSublinearChainDriftFrom or HasBoundedUncanceledChainDriftFrom from IsPointwiseRayContinuous + IsFrameFunction, or constructing a global 3-frame-additive pointwise-continuous non-quadratic counterexample. Fixed-anchor delta-collar meridian chains require k(delta) -> infinity steps (no_uniform_step_bound_for_delta_collar_meridian_chains), moving-pole 3-frame cancellation faces equatorial partner dispersion 1 <= raySinSq v y1 + raySinSq v y2 + raySinSq v y3 across any moving orthogonal 3-frame of poles (moving_frame_equatorial_dispersion_ge_one), and Q(i)^3 lacks Baire compactness to select a single collar-oscillation piece (InCollarOscillationPiece) with nonempty interior, while linearDriftChain, dedekindRayCut, quarticRayProfile, and signedCubicProfile demonstrate 1/k step-drift accumulation on partial-frame models.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-gleason-qi3-pointwise-to-uniform)

### FQ-GLEASON-FRAME-CARRIERS

`DEFINITION`

Fix the mathematical carriers Q(i)^3, R^3 and C^3 with their standard Hermitian or real inner products. A rational frame function has rational values summing to one on every nonzero orthogonal triple. The real/complex frame-function structures have real values, a supplied weight W, nonzero-scalar invariance, and the orthogonal-frame identity. These are definitions and supplied carriers, not a derivation of Hilbert geometry or of Born probabilities from finite operational rules.

No Born pairing, tensor product, dynamics or quantum operational reconstruction is supplied by this definition. Q(i)^3 is countably infinite despite having dimension three.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-gleason-frame-carriers)

### FQ-GLEASON-C3-CONTINUOUS-FRAME-FUNCTIONS

`CONDITIONAL`

For F : C^3 -> R and W : R, assume GleasonComplex.IsFrameFunctionC F W (complex nonzero-scalar invariance and weight W on each nonzero orthogonal triple) and ContinuousOn F {v | v != 0}. Then there is a complex orthonormal frame p,q,r and real coefficients M,alpha,m with F(v) = (M |<p,v>|^2 + alpha |<q,v>|^2 + m |<r,v>|^2)/||v||^2 for every nonzero v. Signed functions are allowed.

GleasonContinuumDevelopment formalizes continuity-free sInf/sSup bounds (0 <= sInf <= W/3 <= sSup <= W) on S^2 and S^5, continuity-free pure-state and axisymmetric mixed-state Gleason representations, continuity-free reduction of general triaxial mixed states from orthogonal extrema (exists_min_perp_of_max_and_min, mixed_state_gleason_real_of_extrema), compactness extremum attainment under ContinuousOn on sphere3 and sphereC (attainsExtrema_of_continuousOn_sphere3, attainsExtremaC_of_continuousOn_sphereC, nonneg_gleason_real_of_continuousOn_sphere3, complex_eigenvalues_nonneg_and_ordered), and 3D-subspace restriction in finite dimensions d >= 3 (gleason_subspace3D_of_continuousD). Automatic continuity from nonnegativity alone on S^2 without ContinuousOn or AttainsExtrema, and infinite-dimensional trace-class σ-additivity without tightness (IsTightState), remain external to this declaration.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-gleason-c3-continuous-frame-functions)

### FQ-BORN-QI3-CONTINUUM-COMPLETION

`CONDITIONAL`

Package a unique continuous extension of a uniformly ray-continuous nonnegative rational frame function on Q(i)^3 to all complex rays, represented by the embedded tomography matrix with Hermitian symmetry, trace one and complex positive semidefiniteness. Also prove the general converse instance IsUniformlyRayContinuous (quadRay rho). This target retains uniform continuity; it is not the pointwise-to-uniform problem.

The quantitative square-root continuity estimate (abs_quadRay_sub_le_sqrt) and explicit rational modulus rationalRayModulus (isUniformlyRayContinuous_quadRay_constructive) are formalized in GleasonContinuumShadow; factorized Gaussian-rational density-matrix approximation on C^3 (factorizedState3_born_prob_error_le), d >= 3 three-dimensional subspace restriction and principal submatrix overlap compatibility (isFrameFunctionC_restrict3D_of_basis, compat_submatrix3D_overlap, gleason_subspace3D_of_continuousD), and infinite-dimensional l^2(N) tightness vs. basis escape (tail_weight_le_of_tight, basisEscapeState_escapes_to_zero_without_tightness) are formalized in GleasonContinuumDevelopment. Uniform ray continuity on Q(i)^3, R/C Cauchy completion, and finite-rank tightness in infinite dimensions remain explicit continuum imports; pointwise-to-uniform on Q(i)^3 remains FQ-GLEASON-QI3-POINTWISE-TO-UNIFORM (OPEN).

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-born-qi3-continuum-completion)

### TFQ-0007

`PROVED_LEAN`

F001 coordinates finite Hilbert lifts, Born normalization, density-matrix geometry, and dual witness functionals. This gate fixes the order and certifies the finite carrier contract across Lean 4, Rust, and Python: an exact Gaussian-rational state carrier (List GaussRat), a rational effect list (List Rat), and the exact state-effect pairing on one admitted carrier come before channels, QED, QCD, and gravity. In Lean 4 (finite_qm_core_carrier_state_effect_pairing_gate), the unit effect reproduces the carrier norm-squared, complementary effects sum to the carrier norm-squared, scalar rescaling factors homogeneously of degree 2, phase-blind quadratic readouts have vanishing Sorkin I_3, and p = 2 is selected as the unique shared-ray context exponent.

Fix one finite carrier for states, effects, and pairings before dynamics, gauge theory, or gravity.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0007)

### FQ-CHSH-NORM-ADMISSION-COMPARISON

`PROVED_LEAN`

For a declared real normed space, unit vectors and contractive linear effects, the CHSH value is bounded by the sum and difference norms and hence by 4. A supplied parallelogram law gives squared bound 8; Mathlib reconstructs the compatible inner product by polarization. Explicit two-dimensional l1 and linfinity witnesses attain 4, and an l2 witness attains 2sqrt2. The common unbiased binary response tables are nonnegative, normalized and no-signalling. A separate nonnegative global mixture of deterministic signs has CHSH bound 2.

No derivation of the norm, quadratic readout, tensor composition or probability law from primitive difference. Parallelogram reconstruction reformulates inner-product geometry; the CHSH ceiling alone is not asserted to characterize it. Probability-table validity does not establish arbitrary composites or sequential instruments. The remaining task is to derive or weaken the geometric premises under explicitly supplied upstream assumptions.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-chsh-norm-admission-comparison)

## FINITE_HILBERT

### TFQ-0289

`SOURCE_RECORD`

qm_012_density_matrices_as_diagonal_residual_weights.md reads a finite residual-weight distribution as a diagonal density: nonnegative diagonal, trace one, and purity equal to the sum of squared weights. The finite obligation is that diagonal carrier and the purity number computed from the weights alone. Off-diagonal coherences are not fixed by the weights. The note calls them the same non-forced lift that the Born paper found for a Hilbert encoding, so coherence is an import. The claim ledger points at a mechanization name that this record does not replay. AuthorityEffect is None.

Keep diagonal residual weights as a trace-one population shadow and import any off-diagonal coherence.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0289)

### TFQ-0297

`OPEN`

qm_200_inner_product_admission.md is an internal draft whose status box says it does not derive continuum quantum mechanics and mints no authority. The claim ledger header marks QM_200-C0 as a reserved band slot with stub status. The finite obligation is therefore still open: name the sesquilinear form, the coefficient pack, and the failure mode when a second Gram form disagrees. Until that slot is filled, the inner-product import in the previous node has no separate paper discharge beyond the boundary text in qm_122.

Fill or keep open the QM_200 admission slot before any unique inner product is asserted.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0297)

### TFQ-0298

`OPEN`

qm_201_braket_section_admission.md titles the bra-ket section non-canonical. Its status box says the draft does not derive continuum quantum mechanics and mints no authority. The claim ledger marks QM_201-C0 as a reserved band slot with stub status. The finite obligation is a chosen section of the ray: a representative vector for each projective class, with the residual freedom written down. quantum_state.rs keeps an exact ray over Gaussian rationals that is not normalized, and computes scale-free ratios, which is a different choice from a unit-section convention. No file in this slice forces one section.

Declare any bra-ket section explicitly and leave the QM_201 slot open while it is only a stub.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0298)

### TFQ-0308

`OPEN`

qm_204_born_uniqueness_import_boundary.md and its claim ledger leave QM_204-C0 as a reserved band slot with stub status. The finite obligation is open: the boundary is named, and the slot does not yet carry a self-contained finite certificate separating redundant normalization from uniqueness. Until that slot is written, the working statement stays the conditional section in qm_020 and the leftover list in qm_122, not a new discharge. FiniteQM.lean separates five rational import predicates by countermodels, which is a different and narrower check than Gleason at n at least 3. AuthorityEffect is None.

Leave the QM_204 slot open while it is only a reserved band, and do not promote it.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0308)

### TFQ-0313

`OPEN`

qm_202_operator_algebra_shadow.md is an internal draft. The status box says it does not derive continuum quantum mechanics and mints no authority. The claim ledger marks QM_202-C0 as a reserved band slot with stub status. The finite obligation is open: noncommuting endomorphisms of a finite module are not yet a written operator-algebra shadow in that slot. qm_004 already recorded that exact repairs inside one quotient class do not generate a noncommuting algebra, and qm_122 recovers Gaussian-integer matrices only as the scoped stand-in. Those neighboring records do not fill this stub. AuthorityEffect is None.

Keep the QM_202 operator-algebra slot open while the ledger row is only a stub. The checked fragment below is only the 16-element pair of endomorphisms of (Z/4Z)^2; it does not fill that slot. Checked slice (Lean 4 and an independent Python check), one 16-element module (Z/4Z)^2 only: The endomorphisms A = [[0, 1], [0, 0]] and B = [[0, 0], [1, 0]] are additive and (Z/4Z)-homogeneous. Their products are AB = [[1, 0], [0, 0]] and BA = [[0, 0], [0, 1]], and AB - BA = [[1, 0], [0, 3]], which is not the zero matrix. The diagonal pair diag(1, 2) and diag(3, 1) commute, with product diag(3, 2). A is not a scalar matrix. The coefficient ring satisfies 1+1+1+1 = 0 with 1 != 0. The Lean file does not identify that ring with the integers or the Gaussian integers. The QM_202 stub, continuum operator algebra, and any derivation from the qm_122 Gaussian-integer stand-in stay open.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0313)

### TFQ-0314

`SOURCE_RECORD`

The qm_206 cochain-lift paper file proposes a descent functor from finite cochain data to a finite-dimensional Hilbert state space and says the functor is neither full nor faithful. The finite obligation is the non-claim fence in that file: no physical quantum mechanics, continuum Hilbert geometry, or Born uniqueness is derived from first principles, and physical realization remains an imported interface under AuthorityEffect None. Its import ledger marks the Born rule and physical Hilbert geometry as refused in the role of a first-principles derivation.

Price the Born law and continuum Hilbert geometry as imports inside the cochain-lift note.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0314)

### TFQ-0315

`SOURCE_RECORD`

density_matrix.rs accepts an exact density over Gaussian rationals only when it is Hermitian, positive semidefinite by an exact test, and of trace one, and it separates that operator from the population shadow of its diagonal. The finite obligation is that split. The shadow of a pure projector and the shadow of a classical mixture can agree while the coherences differ, and the module says those coherences are reported rather than dropped. quantum_state.rs keeps unnormalized rays and applies a declared squared-modulus rule for computational-basis weights.

Validate exact finite densities separately from their classical population shadows.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0315)

### TFQ-0316

`SOURCE_RECORD`

The package README in 001_from_primitive_difference_to_quantum_mechanics says the book does not derive quantum mechanics from primitive difference and that a finite Gauss-integer matrix algebra is not ordinary matrix algebra over the complex numbers. Chapter 2 is titled as the conditional Hilbert lift and Born normalization. The finite obligation of this node is to match that floor: F001.S000 coordinates the lift, and the chapter is a consolidation record, not a new existence argument. The README classifies steps as formal finite results, source claims, candidate mirrors, continuum interfaces, or open bridges.

Use the F001 package as the floor match for a conditional lift, with the continuum Hilbert step still open.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0316)

## FINITE_QM_DYNAMICS

### FQ-COMMUTATOR-TRACE-OBSTRUCTION

`PROVED_PROSE`

In nonzero finite dimension, trace cyclicity gives tr[A,B] = 0 while tr(lambda I) = n lambda, so [A,B] = lambda I forces lambda = 0: canonical [X,P] = i hbar I has no finite-dimensional representation. Lean covers 2x2 integer matrices; Rust covers d=3 over Q(zeta_24).

The n x n argument is the prose proof in the statement and needs a scalar field in which n is nonzero (characteristic 0 suffices). Lean states only the 2x2 case (wintner_wielandt_dim2_obstruction over Z, weyl_heisenberg_finite_trace_obstruction over Q, tr_comm2_vanishes); Rust checks d = 3 over Q(zeta_24).

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-commutator-trace-obstruction)

### FQ-DISCRETE-DYNAMICS-DICHOTOMY

`COMPUTATIONALLY_CHECKED`

For a declared finite unitary step, finite order is decided by cyclotomic characteristic factors with replay; the Lean example is the Pythagorean rotation (3/5,4/5), whose powers never return to the identity (pythagorean_rotation_order_infinite). Two bookkeeping theorems (periodic_sector_requires_declaration, aperiodic_sector_closure_no_declaration) hold by rfl on declared price constants and carry no independent mathematical content.

Lean states that no power of the Pythagorean rotation (3/5, 4/5) is the identity (pythagorean_rotation_order_infinite). The cyclotomic decision procedure for a general declared step is a native replay. periodic_sector_requires_declaration evaluates a declared constant.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-discrete-dynamics-dichotomy)

### FQ-DISCRETE-TIME-STONE-AMBIGUITY

`COMPUTATIONALLY_CHECKED`

The two-state toggle has no report-level square root (no_bool_half_step); complex interpolants are not unique because of matrix-logarithm branches (interpolant_not_unique, branch_ambiguity_distinct, stone_discrete_generator_ambiguity); dense-orbit closure already uses an ambient topology and selects no one-parameter interpolation.

Lean states that the Boolean toggle has no square root as a map Bool -> Bool (no_bool_half_step). The non-uniqueness of complex interpolants rests on two explicit Gaussian matrices checked natively; the cited branch theorems distinguish labels only.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-discrete-time-stone-ambiguity)

### FQ-GAP-STONE-CONTINUOUS-TIME

`CONDITIONAL`

Continuous time and the Stone theorem are not constructed: strong continuity, one-parameter group and generator selection are priced interfaces; rational entries alone do not imply infinite order. Causal order between events is also admitted externally (GAP-C1000-001, declared_assumption, non-blocking): Q(zeta_n) carriers supply no relation between spacetime events.

Standing slice: the integers 3, 4 and 5 satisfy 3 * 3 + 4 * 4 = 5 * 5, and for all natural numbers a and b, if 5 * a * a = 4 * b * b then a = 0 and b = 0. Outside this slice, continuous time and the Stone theorem are not constructed: strong continuity, one-parameter group and generator selection are priced interfaces; rational entries alone do not imply infinite order. Causal order between events is also admitted externally (GAP-C1000-001, declared_assumption, non-blocking): Q(zeta_n) carriers supply no relation between spacetime events. Specified on the carrier: continuous time = a Q-parameter group extending the Z-action of a unit step; this needs roots of every order, which the rational 2x2 Pythagorean rotation lacks already at order two (no rational half-step; a half-step exists only after adjoining sqrt 5), so continuous time requires a carrier extension and a generator choice. Discrete Cayley unitary steps U_H(t) = (I - i t H)(I + i t H)^(-1) on 2x2 Hermitian Q(i) generators (with projective-tangent composition law (t1+t2)/(1 - t1*t2*||H||^2), south-pole collision -I_2 at t1*t2*||H||^2 = 1, and Born trace invariance) are kernel-checked. Open: the general triviality of Q-parameter groups over Q(i) (needs unique factorisation in Z[i]); strong continuity and the R-completion remain declared external imports. Discrete step aliasing and non-trivial Pythagorean rotation powers without rational angle logarithms remain mechanized.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-gap-stone-continuous-time)

### FQ-EVERETT-RATIONAL-SECTOR-BOUNDARY

`COMPUTATIONALLY_CHECKED`

Equal-weight branch counting in a forking tree reproduces Born weights iff all weights are rational. For Born weights in Q(zeta_n)^+ minus Q (witness conductor 5, weights (5 +- sqrt5)/10) no finite integer fine-graining N = sum m_j gives m_j/N = w_j (witness polynomial 5x^2-5x+1 has no rational root).

Lean states the two-outcome case: rational weights p0/D, p1/D have an equal-weight fine-graining. For the witness polynomial 5x^2 - 5x + 1 Lean checks the rational-root candidates; the multi-outcome iff is not in Lean.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-everett-rational-sector-boundary)

### FQ-GAP-REAL-EMBEDDING-CHOICE

`COMPUTATIONALLY_CHECKED`

Reviewed scope: Exact quadratic-field Gram/conjugate coefficients, a mixed signature control and real-root inequalities are checked; the fake 9/4 root is explicitly rejected.

Unmet after the PFP review: Formalize the coefficient-to-real embedding homomorphisms, full Gram PSD and cyclotomic fixed-field degree identification. A declared evaluation is not that embedding. The broader source statement is kept in pfp_review.prior_statement.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#fq-gap-real-embedding-choice)

### DS-QM030-GRADED-PATHSUM

`COMPUTATIONALLY_CHECKED`

Reviewed scope: Exact two-state path enumeration, matrix powers and graded composition agree on retained lengths, including zero.

Unmet after the PFP review: Prove the full path-enumeration/matrix-power bridge and transport to a selected physical dynamics; a weighted graph and chosen grading are inputs. The broader source statement is kept in pfp_review.prior_statement.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#ds-qm030-graded-pathsum)

### DS-QM030-UNGRADED-OVERCOUNT

`COMPUTATIONALLY_CHECKED`

Reviewed scope: Actual acyclic arrays give Z20=d+ab and (Z²)20=2d+3ab, with pure and mixed-length controls.

Unmet after the PFP review: Grading is one sufficient bookkeeping choice. Do not claim that every possible ungraded formulation is not possible or that the old arithmetic identity was a path-count theorem. The broader source statement is kept in pfp_review.prior_statement.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#ds-qm030-ungraded-overcount)

### DS-QM030-TRANSFER-OPERATOR-SHADOW

`COMPUTATIONALLY_CHECKED`

Reviewed scope: All coefficients of AB, (AB)v, A(Bv), fA, f(Av), and (fA)v agree on exact retained inputs.

Unmet after the PFP review: Formalize the full arbitrary finite action/dual sum transport; the state carrier, linearity and coefficients are supplied. The broader source statement is kept in pfp_review.prior_statement.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#ds-qm030-transfer-operator-shadow)

### DS-CONTINUOUS-TIME-EXP-GENERATOR

`IMPORTED_ASSUMPTION`

The one-parameter family T(t)=exp(tH), the generator H=log T and the continuum path integral need real/complex time, convergence and a measure; none is constructed from the finite transport calculus. Refused as finite.

The one-parameter family T(t) = exp(tH), the generator H = log T, and a continuum path integral stay imported. They still ask for real or complex time, a convergence oracle, and a measure, and none of those is constructed from the finite transport calculus. Generator selection among the odd branch energies stays a priced interface. The Boolean toggle, the two scale-4 matrices, the Cayley polynomial, the branch energies, and the absent nilpotent integer logarithm of the swap are one finite case.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#ds-continuous-time-exp-generator)

### DS-QM032-FINITE-FEYNMAN-SHADOW

`COMPUTATIONALLY_CHECKED`

Reviewed scope: Two-path interference has residual 2pq, including cancellation and rational controls.

Unmet after the PFP review: Supply action weights, refinement, measure and convergence before invoking a Feynman continuum formula. The broader source statement is kept in pfp_review.prior_statement.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#ds-qm032-finite-feynman-shadow)

### DS-QM032-CONTINUUM-LIMIT-CONDITIONAL

`COMPUTATIONALLY_CHECKED`

Affine restriction maps on declared singleton states compose and the states are compatible; retained ambient separations show that this bookkeeping alone supplies no convergence bound. If compatible refinements and a convergence certificate are supplied a limit object is defined; none is supplied here.

Unmet after the PFP review: Specify compatible approximation spaces, a common embedding/topology, quantitative error and a real convergence proof before any continuum limit. This example does not refute a correctly hypothesized convergence theorem. The broader source statement is kept in pfp_review.prior_statement.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#ds-qm032-continuum-limit-conditional)

### DS-QM033-SCHRODINGER-DISCRETE-COCHAIN

`COMPUTATIONALLY_CHECKED`

Reviewed scope: Full Gaussian Hψ and derivative coordinates reproduce zero instantaneous mass rate and the nonzero exact Euler drift formula.

Unmet after the PFP review: Derive H and its units/interface; construct an exact propagator and prove the formal matrix-to-rate transport. No differential equation solution or continuum limit is provided. The broader source statement is kept in pfp_review.prior_statement.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#ds-qm033-schrodinger-discrete-cochain)

### DS-QM033-064-074-083-QHELD-CONTINUUM

`IMPORTED_ASSUMPTION`

Continuous Hilbert-space differential equation, continuous Lie-group gauge lift, Minkowski light-cone causality and Kraus decomposition are each held as external L2 observer lifts; stub-style rows that share one claim: continuum non-promotion.

Held outside the programme by declaration.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#ds-qm033-064-074-083-qheld-continuum)

### DS-QM034-035-050-051-095-RESERVED-STUBS

`CONDITIONAL`

Unitary finite shadow, Hamiltonian generator admission, Dirac equation admission, spinor structure admission, Copenhagen as authority shadow and the 200-series slots 200/202/203/204/205 have 1-row ledgers that only reserve a slot. They contain no claim; recorded as OPEN, not as results. Papers carry release headers over internal stub bodies where I opened them (034, 035, 050, 051, 202, 203, 205).

Finite rational Cayley unitary shadow U=(I-tJ)(I+tJ)^{-1} and 2D Dirac/Clifford spinor relations are mechanized in DerivationDagQMClosure.lean; full monograph expansions remain conditional on unitary/Hamiltonian/spinor imports.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#ds-qm034-035-050-051-095-reserved-stubs)

### DS-QM040-GAUSSINT-LAMBDA-COMMUTATOR-WITNESS

`COMPUTATIONALLY_CHECKED`

Reviewed scope: All cyclic identities [Li,Lj]=2ir Lk hold entrywise at retained scales, and declared coordinate projectors are idempotent.

Unmet after the PFP review: Formalize every Gaussian matrix entry and projector relation in Lean, then transport to the proposed Lambda mechanism. No dynamics is selected by these witnesses. The broader source statement is kept in pfp_review.prior_statement.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#ds-qm040-gaussint-lambda-commutator-witness)

### DS-QM041-HEISENBERG-PICTURE-FINITE

`COMPUTATIONALLY_CHECKED`

Reviewed scope: The two exact expectation pairings agree on the declared two-state carrier.

Unmet after the PFP review: Transport the expanded quadratic identity to full Gaussian matrices, and supply any selected time law, Hamiltonian and physical readout. The broader source statement is kept in pfp_review.prior_statement.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#ds-qm041-heisenberg-picture-finite)

### DS-QM043-DECOHERENCE-FUNCTIONAL-IMPORT

`IMPORTED_ASSUMPTION`

D_jk = Tr(C_j rho C_k^dagger) is imported with no representation bridge to the programme; positive semidefiniteness (rho>=0) and trace-one (completeness) are standard consequences under imported premises.

The formula D_jk = Tr(C_j rho C_k^dagger), a density operator, class operators, and a bridge from finite transport stay imported. Positive semidefiniteness and trace one for a general history model stay imported. The integer Gram square, the determinant identity, and the cleared witnesses (1, 1) over 2 and (3, 4) over 5 are one finite case.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#ds-qm043-decoherence-functional-import)

### DS-QM043-OFFDIAG-GLOBAL-WEIGHT-IDENTITY

`PROVED_LEAN`

For D=(d11,d12,d22) in Z^3, globalWeight(D) - localDiagonalWeight(D) = 2 d12. Phase-class descent to H^1(G;U(1)) for a declared U(1) cocycle (C5) is OPEN.

C5 phase-class descent has a Lean obligation only.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#ds-qm043-offdiag-global-weight-identity)

### TFQ-0008

`PROVED_LEAN`

After the finite carrier, the required dynamics are finite: an instrument or measurement update, a path sum on a finite graph, a unitary or Hamiltonian shadow on a finite matrix, and a channel that is either exact or explicitly imported. The derivation note leaves the step from stochastic kernels to completely positive maps as a gap. Python, Rust, and Lean 4 must each state the finite map and the hypothesis it uses. A numerical CPTP check at a fixed tolerance is a diagnostic. It does not authorize the exact channel.

Separate finite instruments, path sums, and channels from any continuum generator. Checked slice, status unchanged. Narrowed in Lean 4 and an independent Python verifier to three exact rational components and non-equivalence fences over Q: (1) finite projective measurement instruments (outcome projections proj0, proj1 and projective dephasingChannel) trace additivity and idempotence, plus 2-branch finite diamond graph path-sum destructive/constructive interference (finite_instrument_trace_preservation_and_idempotence, diamond_path_sum_interference_identities); (2) rational Cayley unitary norm conservation (1 - t^2)^2 + (2t)^2 = (1 + t^2)^2 vs. first-order Euler generator norm inflation (1 + t^2) - 1 = t^2 > 0 (and 4 at t = 2), plus replay of the FINITE_QM_DYNAMICS C_4 cochain syndromes (cayley_unitary_norm_conservation_exact, euler_first_order_generator_norm_inflation_fence, fq_dynamics_cochain_syndromes_and_shadow_replay); and (3) the stochastic-to-CP gap witness (2x2 matrix transpose preserves trace, determinant, and diagonal stochastic states yet yields negative determinant -1 and negative quadratic form -2 on the 2-qubit Bell partial transpose swap block), the numerical CPTP tolerance false-green fences for trace drift 1 + eps / 2 and negative Choi eigenvalue -eps / 2, and the exact rational 2-Kraus bit-flip channel trace identity (transpose_map_preserves_trace_det_and_diagonal_states, stochastic_to_cp_gap_partial_transpose_bell_witness, numerical_cptp_tolerance_false_green_trace_drift_fence, numerical_cptp_tolerance_false_green_negative_choi_eigenvalue_fence, exact_kraus_bit_flip_channel_trace_identity).

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0008)

### TFQ-0237

`OPEN`

QM_203 is an internal stub whose status box says it does not derive continuum quantum mechanics, physical dynamics, or authority. Every mechanism slot except the authority ceiling is marked open: carrier, primitive difference, zero relation, observer, witness, residual, quotient, and completion law. The non-claim box refuses a derivation of quantum mechanics, a forced Hilbert space, and a selected Born rule. Finite Quantum Mechanics section 13.1 separates the record distribution, the state conditioned on a record, and one actual event.

Leave definite-outcome selection undeclared until a packet-local carrier and zero relation are supplied.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0237)

### TFQ-0238

`OPEN`

QM_205 reserves a pointer-basis slot and, in the binding status box, says it does not derive continuum quantum mechanics or mint authority. Primitive difference, carrier, zero relation, observer, witness, residual, quotient, and completion law are all open. The non-claim text refuses a derivation of Hilbert uniqueness, the Born rule, continuum dynamics, or authority, and it asks for a first prose pass plus a populated claim ledger. Section 13.1 of Finite Quantum Mechanics lists preferred records as a separate measurement problem: which alternatives stay distinguishable under the actual apparatus.

Do not treat a pointer basis as selected by the conditional update; the stub still lacks a declared carrier.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0238)

### DYN-CLASSICAL-HAMILTON-NOETHER

`CONDITIONAL`

On a path-connected with every loop contractible plane domain with omega=dq wedge dp, a C1 area-preserving vector field has a Hamiltonian H with qdot=H_p and pdot=-H_q. For H=p squared/2 the q-translation charge p is conserved.

Area preservation gives u_q+v_p=0, hence alpha=u dp-v dq is closed. Exactness on the path-connected with every loop contractible domain supplies H. For the specified H, pdot=-H_q=0. Coordinates, regularity, topology and flow are supplied, not derived from the primitive. Independent proof review or Lean formalization is still required.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#dyn-classical-hamilton-noether)

### DYN-ALGEBRAIC-HAMILTON

`CONDITIONAL`

Every Q(i)-linear adjoint-preserving derivation of the full algebra M_d(Q(i)), for positive d, has the form delta(A)=-i[H,A] for a Hermitian H, unique modulo a rational scalar identity.

Set S=sum_j delta(E_j1)E_1j. Leibniz on E_ab E_j1 shows [S,E_ab]=delta(E_ab). Adjoint preservation makes S+S adjoint central, so replace S by its anti-Hermitian part. H=iS works. The commutant of the full matrix algebra is scalar, and Hermitian scalars in Q(i) are rational. This gives no time parameter or flow. Independent proof review or Lean formalization is still required.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#dyn-algebraic-hamilton)

## CONTINUUM_INTERFACE

### TFQ-0085

`OPEN`

F002 coordinates named continuum interfaces. Its floor file says the shelf is an interface inventory, not a continuum derivation. Admission allows finite cochain complexes to be named. Topology, limits, completeness, smoothness, transport, coefficient choice, and physical interpretation stay open. The exit contract is a claim map whose ceiling does not exceed the evidence, plus a gap register for every missing bridge. Python, Rust, and Lean 4 may compute a finite shadow. They may not relabel that shadow as a continuum limit.

Leave topology, limits, smoothness, and physical interpretation as named open interfaces.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0085)

### TFQ-0112

`SOURCE_RECORD`

floor.yaml for F002 says the floor coordinates named continuum interfaces, including scaling limits, smooth language, and observer frames, and that a consolidated mark is an interface inventory rather than a continuum derivation. Admission lets finite cochain complexes be named while topology, limits, completeness, smoothness, transport, coefficient choice, and physical interpretation remain open. What is finite is the permission to name a finite complex. What is not discharged is any limit object. The continuum limit stays GAP, and the Einstein equation is not discharged.

GAP: continuum limit. Floor text is an inventory coordinate, not a derivation.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0112)

### TFQ-0116

`SOURCE_RECORD`

Shelf S001 is empty. No book is admitted. The README keeps GAP-F002-S001-001 open and parks a Pontryagin dual of a declared free integer group, a Haar coordinate, and pi used as a normalization, as named adjoining inventory. That record is not an F000 derivation target and not a bridge theorem. What is finite is the adjoining file and its refused flags. What is not discharged is a source-mapped bridge with an explicit carrier, allowed lifts, a residual invariant, a replay condition, and a certificate role. A shelf reservation does not discharge the continuum limit, and it does not discharge the Einstein equation.

GAP-F002-S001-001 stays open. Named adjoining is not a bridge theorem.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0116)

### TFQ-0117

`OPEN`

named_adjoining.yaml refuses several promotions. Pi is not minted from an exact rational residual. A circle group is not obtained from l1 mass. The dual of a finite cyclic group is that same finite cyclic group, not a circle. Free integers are not forced by an N equals 3 leftover. Pontryagin duality is not derived in the file, and Haar uniqueness does not select the factor two pi. What is finite is the described rational leftover and the refusal list. What is not discharged is a derived circle gauge group and the continuum limit. The gap stays open, and the Einstein equation is not discharged.

GAP-F002-S001-001 remains open. Finite cyclic dual is not sold as a circle group. Checked slice, status unchanged. Narrowed in Lean 4 and an independent Python verifier to three exact finite/algebraic components and refusal fences: (1) finite cyclic self-duality on Fin N (card = N, N-fold periodicity (N * k * x) % N = 0) and the N = 3 countermodel (|Fin 3| = 3, (1 + 1) % 3 = 2 != 0 yet (x + x + x) % 3 = 0 for all x in Fin 3), showing that a non-exponent-2 N = 3 witness does not force free integers Z or U(1) (finite_cyclic_dual_cardinality, finite_cyclic_periodicity, z3_not_exponent_two_yet_torsion_three_fence); (2) exact character orthogonality over Gaussian rationals Q[i] on Z/4Z (mu4_add_mod4_homomorphism, chi4_unit_gaussian_norm, z4_character_orthogonality_exact, z4_nontrivial_character_sum_zero); and (3) replay of the C_4 cochain holonomy syndrome (400) and sign-fiber destructive cancellation gap (4), together with the Haar period-independence fence showing that unit-mass normalization (1 / P) * P = 1 holds for every nonzero period P != 0 and does not select 2 * pi (c4_cochain_syndrome_and_sign_fiber_gap_replay, haar_normalization_period_independence_fence, haar_period_calibration_injective).

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0117)

### TFQ-0118

`OPEN`

Package 007 separates finite evidence from open continuum obligations. Its README says a pillar counts as a checked row only when the claim ledger marks it finite_checked or mechanized and axiom-audited. Five obligations stay open: polynomial density, metric completion, semantic normal forms, general chain maps, and a specific interacting theory. What is finite is cyclic inclusion and separating character sums inside a declared budget. What is not discharged is that interacting theory and the continuum limit, which remains GAP. A fixed-size enclosure is not smooth spacetime.

Open rows include cdx2.interacting_qft and cdx2.haar_continuous_density. Continuum limit stays GAP. Checked slice, status unchanged. Narrowed in Lean 4 and an independent Python verifier to three exact finite/algebraic components and scope fences: (1) injective dyadic cyclic inclusion dyadicInclude : Fin N -> Fin (2 * N) (x -> 2 * x), modular-addition homomorphism, and non-surjectivity onto Fin (2 * N) (dyadicInclude_injective, dyadicInclude_add_mod_hom, dyadicInclude_misses_odd_residue); (2) point-separating dual character sums on Z/4Z over Q[i] (z4_character_point_projector_exact, z4_characters_separate_distinct_points); and (3) the discretization-defect fence for f(t) = t^2 showing that the left Riemann defect 1/3 - S_N(t^2) = (3 * N - 1) / (6 * N^2) > 0 is strictly positive for all finite budgets N >= 1, together with the quartic interacting EOM superposition defect 3 * g * a * b * (a + b) showing that linear superposition at a = b = 1 holds iff g = 0 (discretization_defect_closed_form, discretization_defect_strictly_positive_for_all_finite_N, discretization_defect_dyadic_budget_table, quartic_superposition_defect_identity, quartic_superposition_at_unit_iff_free).

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0118)

### TFQ-0119

`OPEN`

circle_haar.lean imports a normalized Haar measure and states an injective cyclic inclusion. Its header says the dyadic direct limit is not asserted to equal the completed circle. The package README treats those as different objects. What is finite is the cyclic inclusion and the character identity the ledger can mark mechanized. What is not discharged is metric completion for every continuous observable, Pontryagin completion classification, and the continuum limit. A circle integral is not the Einstein equation and not quantum gravity.

cdx2.pontryagin_completion_classification stays open. Dyadic direct limit is not the completed circle. Checked slice, status unchanged. Narrowed in Lean 4 and an independent Python verifier to three exact rational components and non-equivalence fences over Q: (1) dyadic direct-system single-step and multi-step transition invariance for dyadicRatVal k m = m / 2^k, and unit total mass (2^k) * (1 / 2^k) = 1 of the level-k uniform Haar partition (dyadic_direct_limit_step_invariant, dyadic_direct_limit_multi_step_invariant, dyadic_haar_uniform_sum_one); (2) constructive proof that (2^k) % 3 != 0 and 3 * m != 2^k for all k, m : Nat, so the rational 3-torsion circle point 1/3 is never equal to any dyadic fraction m / 2^k and is omitted from the uncompleted dyadic direct limit (two_pow_mod_three_nonzero, three_mul_ne_two_pow, one_third_not_dyadic_fraction); and (3) the uncompleted dyadic Cauchy sequence dyadicOneThirdApprox n = (4^n - 1) / (3 * 4^n) whose residual 1 / (3 * 4^n) contracts by 1/4 per step yet remains strictly positive at every finite stage n (four_pow_sub_one_mod_three_zero, dyadic_cauchy_approx_one_third_residual, dyadic_cauchy_approx_strictly_below_one_third, dyadic_cauchy_approx_table).

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0119)

### TFQ-0120

`SOURCE_RECORD`

Wilsonian code fits an exact rational Neville polynomial to declared finite lengths and returns a proxy for an infinite-volume number together with a pairwise spread. The README flags that proxy as an uncertified extraction unless an external monotone remainder certificate is supplied. What is finite is the input chain and the rational elimination of inverse-square corrections. What is not discharged is thermodynamic-limit convergence, a gravitational continuum limit, and a physical cosmological constant. The proxy is not the Einstein equation.

UNCERTIFIED_EXTRACTION_PROXY does not discharge the continuum limit or a physical cosmological constant.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0120)

### TFQ-0121

`SOURCE_RECORD`

meron_source_field.rs stores a supplied temperature and source target with an exact rational error majorant. The field interval is a declared enclosure of one parameter, and the header says infinite-volume and splitting arguments are written elsewhere. This file is not a gravitational stress tensor and not a measurement of a cosmological constant. What is finite is the rational center, radius, and majorant on a declared site count. What is not discharged is the physical cosmological constant, GAP, and any continuum limit of the chain. The plan does not discharge the Einstein equation.

GAP: physical cosmological constant. The rational enclosure is not infinite-volume gravity.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0121)

### TFQ-0123

`OPEN`

TransportCell.lean adds loss ledgers valued in the natural numbers and checks associativity of that addition. The atlas Python twin uses floating values and tests one exactly representable triple. GAP-F002-S000-002 says the two arms are different carriers and that neither witnesses the other. GAP-F002-S000-001 leaves an 11-dimensional supergravity triangulation unbuilt. What is finite is either the natural-number sum or the float instance, not both as one object. What is not discharged is transport into a smooth frame and the continuum limit. The ledger is not the Einstein equation.

GAP-F002-S000-002 carrier mismatch and GAP-F002-S000-001 supergravity triangulation stay open. Checked slice, status unchanged. Narrowed in Lean 4 and an independent Python verifier to three exact finite/algebraic components and non-equivalence fences: (1) Natural-number transport cell monoid associativity, unit laws, loss monotonicity, and zero-loss characterization (nat_transport_cell_assoc, nat_transport_cell_unit_laws, nat_transport_loss_monotonicity_and_zero_iff); (2) the GAP-F002-S000-002 carrier mismatch showing that sub-ulp floating/dyadic absorption associates on the sub-unit triple (1/2, 1/4, 1/8) but breaks associativity on (1, 1/16, 1/16) (1 != 9/8), and that 1 in Nat has no half so no additive homomorphism Q -> Nat preserves 1 (dyadic_triple_exact_coincidence, gap_f002_s000_002_float_absorption_breaks_associativity, gap_f002_s000_002_nat_not_divisible_carrier_mismatch); and (3) the GAP-F002-S000-001 11D supergravity simplex face-count skeleton (C(12, k+1) with 4095 total faces and hinge dimension 9 != 2), SO(2) frame rotation blindness of scalar loss ledgers, and 66-component 11D Ricci trace underdetermination (simplex_11d_combinatorial_skeleton_counts, simplex_11d_hinge_codimension_and_euler_characteristic, transport_loss_ledger_discards_frame_rotation_fence, scalar_loss_ledger_underdetermines_11d_ricci_fence).

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#tfq-0123)

### CAW-LOHMILLER-SLOTINE-2026-SOURCE

`SOURCE_RECORD`

Lohmiller and Slotine (Proc. R. Soc. A 482: 20250413, 2026, doi:10.1098/rspa.2025.0413) state that the Schrodinger equation is solved exactly by summing, over the branches j of a multi-valued classical action phi_j solving the Hamilton-Jacobi equation, the waves sqrt(rho_j) exp(i phi_j / hbar), where rho_j is the classical density transported along the same flow (Lemma 3.1, Theorem 3.2); that wave collapse follows from a classical density update (Lemma 3.3); that the construction extends to Klein-Gordon, Pauli, Dirac and Maxwell equations (Section 4); and that a classical spinor detector pair reproduces the EPR correlation -n1.n2 (Example 4.1). This node records the paper as published. Review clarification: stationary eigenwaves need not have classical phase; the harmonicity criterion requires H=C=0, and the relativistic constructions remain unchecked.

Record only. The claim nodes CAW-* state which parts hold, under what condition, and which fail.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#caw-lohmiller-slotine-2026-source)

### CAW-SCHRODINGER-RESIDUAL-IDENTITY

`PROVED_LEAN`

In any commutative ring with derivations d_t, d_x (and d_y, d_z), with I*I = -1, h*hi = 1, constants I and hi, and a phase factor E obeying dE = I*hi*(d phi)*E for each derivation, the wave a*E satisfies a * S[aE] = E * (I*h*C - a^2*H + h^2*mi*a*Lap(a)), where S is twice the Schrodinger residual i h d_t psi + (h^2/2m) Lap psi - V psi, H is twice the Hamilton-Jacobi residual, C is the continuity residual of rho = a^2, mi is the inverse mass, and Lap is d_x d_x (one dimension) or d_x d_x + d_y d_y + d_z d_z (three dimensions, constant isotropic mass).

No vector potential and no position-dependent metric M(x); exp is not constructed, only its derivative law is supplied. The identity contradicts the step in the proof of Lemma 3.1 that treats rho_j as having no x-dependence.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#caw-schrodinger-residual-identity)

### CAW-EXACTNESS-IFF-HARMONIC-AMPLITUDE

`PROVED_LEAN`

If phi solves the Hamilton-Jacobi equation, rho = a^2 solves the continuity equation, and a, E, hbar and the mass are invertible, then a*E solves the Schrodinger equation if and only if Lap(a) = 0 (d_x d_x a = 0 in one dimension; the three-dimensional Laplacian in three dimensions). Under the two classical equations, a times the doubled Schrodinger residual equals hbar^2 m^-1 a Lap(a) E.

Same scope as CAW-SCHRODINGER-RESIDUAL-IDENTITY. Invertibility of a and E is assumed; zeros of the amplitude (nodes, caustics) are outside the statement.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#caw-exactness-iff-harmonic-amplitude)

### CAW-LEMMA-3-1-AS-STATED

`REFUTED`

Lemma 3.1 of the source, read as printed (every branch wave sqrt(rho_j) exp(i phi_j/hbar) with phi_j solving Hamilton-Jacobi and rho_j any density transported by the classical continuity equation solves the Schrodinger equation exactly), is refuted. Counterexample 1: V = 0, momentum 0 and a Gaussian ensemble of initial positions (an ensemble Theorem 2.4 allows) with probability density rho_0 = exp(-x^2/2 sigma^2)/(sigma sqrt(2 pi)), of integral 1; phi = 0 and rho = rho_0 solve both classical equations, but the Schrodinger residual of sqrt(rho) is (hbar^2/8 m sigma^4)(x^2 - 2 sigma^2) (2 pi sigma^2)^(-1/4) exp(-x^2/4 sigma^2), nonzero; the exact free solution spreads, with |psi(0,t)|^2 = (2 pi sigma^2)^(-1/2) (1 + hbar^2 t^2/4 m^2 sigma^4)^(-1/2), while the construction keeps (2 pi sigma^2)^(-1/2). Counterexample 2, starting from constant amplitude and zero phase: with c = 3 lambda/2m, a = 1/(1 + c x t^2), phi = lambda t x^3 and V = -lambda x^3 - 9 lambda^2 t^2 x^4/2m solve both classical equations where 1 + c x t^2 > 0, with a(x,0) = 1 and phi(x,0) = 0, and the Schrodinger residual is hbar^2 c^2 t^4 / (m (1 + c x t^2)^3) times the phase (18/125 at x = t = m = hbar = lambda = 1). This node does not decide Theorem 3.2: the source's branch construction integrates point-source kernels against initial data, and these data are not shown here to be admitted branches of that construction; see CAW-KERNEL-RESTRICTED-CLAIM.

The counterexamples are SymPy witnesses on explicit real functions, not Lean theorems: a Lean witness needs Mathlib real analysis or a concrete differential ring. The verdict concerns the lemma as printed, not the authors' later restriction to point-source kernels (CAW-SOURCE-EXCHANGE-2026).

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#caw-lemma-3-1-as-stated)

### CAW-BRANCH-SUM-OF-EXACT-BRANCHES

`PROVED_LEAN`

The one-dimensional Schrodinger residual is additive over finite branch sums, so a finite sum of branch waves is exact if and only if the branch residuals sum to zero. In particular a finite sum of exact branches is exact. Nonzero branch residuals can cancel, so exactness of every branch is sufficient but not necessary for exactness of the sum: with V = 0 and phi = 0, the amplitudes 2 + cos x and 2 - cos x each satisfy both classical equations, have Schrodinger residuals -(hbar^2/2m) cos x and +(hbar^2/2m) cos x, and sum to the exact constant wave 4. Combined with CAW-EXACTNESS-IFF-HARMONIC-AMPLITUDE, the branch sum is exact whenever every branch amplitude is harmonic and both classical equations hold on every branch.

Finite sums only; the source also sums over continuous families (initial positions, turn rates), which needs integrals and convergence not formalized here.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#caw-branch-sum-of-exact-branches)

### CAW-PAPER-EXAMPLES-HARMONIC-CLASS

`COMPUTATIONALLY_CHECKED`

The checked local branches have harmonic amplitude and zero Schrodinger residual: a=t^(-1/2), phi=m x^2/(2t), V=0 in one dimension for t>0; the stationary outgoing three-dimensional radial branch a=1/r, phi=p r-p^2 t/(2m), V=0 for r>0; constant-amplitude free phases; a=(sin omega t)^(-1/2), phi=m omega x^2 cot(omega t)/2, V=m omega^2 x^2/2 for 0<omega t<pi; and the free two-dimensional initial-position kernel a=1/t, phi=m r^2/(2t), V=0 for t>0. Overall constant factors are omitted and m,hbar,omega are positive. The 1/r branch is not the time-dependent free kernel in three dimensions. The stationary outgoing two-dimensional radial choice a=r^(-1/2), phi=p r-p^2 t/(2m), V=0 satisfies both classical equations but has nonzero Schrodinger residual for r>0.

These are checks of the listed local branches, not their normalisation, delta initial limits, wall conditions, composition or unitarity. Exact local branches are not limited to quadratic potentials: a=1, phi=lambda(x^3-3xy^2), V=-9 lambda^2(x^2+y^2)^2/(2m) is an exact branch in a quartic potential (cubic_potential_exact_branch_2d). It does not establish an exact classical propagator for that potential.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#caw-paper-examples-harmonic-class)

### CAW-STEP-BARRIER-MATCHING

`REFUTED`

For the step potential of Example 3.8 with 0 < pT < p0, the printed conditions (p0/M) rho0 = (p0/M) rhoT + (pT/M) rhoR and (rhoT + 2 rhoR)(p0/M)^2 = (rho0 + rhoR)(p0/M)^2 = ((p0/M)^2 + (pT/M)^2) rhoT have no solution with rho0 > 0, also after replacing the first by the flux balance p0 rho0 = pT rhoT + p0 rhoR; the textbook densities ((p0-pT)/(p0+pT))^2 rho0 and (2 p0/(p0+pT))^2 rho0 violate them; below the barrier no real nonnegative amplitudes satisfy continuity of psi and psi prime. The final wave of Example 3.8 is the textbook one, quoted rather than derived.

Refutes the derivation of the coefficients in the example, not the textbook wave.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#caw-step-barrier-matching)

### CAW-QUATERNION-ACTION-CHAIN-RULE

`REFUTED`

The source states that eq. (3.2) holds for quaternion actions. For the pure quaternion path A(s) = (pi/2)(cos s i + sin s j), exp(A(s)) = cos s i + sin s j, whose derivative -sin s i + cos s j differs from A'(s) exp(A(s)) = -(pi/2) k and from exp(A(s)) A'(s) = (pi/2) k. The exponential chain rule used in the proof holds only when the action commutes with its derivatives, for example a fixed rotation direction, which is the case used in Section 4(b).

Witness in SymPy only; the Pauli and Dirac derivations with fixed direction are not checked here (see CAW-RELATIVISTIC-EXTENSIONS).

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#caw-quaternion-action-chain-rule)

### CAW-COLLAPSE-AS-DENSITY-UPDATE

`IMPORTED_ASSUMPTION`

Lemma 3.3 replaces the classical density by a delta distribution at the recorded value y_k and reads the resulting wave as the eigenwave of the measured operator. The replacement is assumed, not obtained from the Hamilton-Jacobi or continuity equations; it restates the projection rule in density language.

No dynamics in the source produces the update; the source itself calls the classically-based reading one of two readings with the same predictions.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#caw-collapse-as-density-update)

### CAW-BORN-RULE-RETAINED

`IMPORTED_ASSUMPTION`

The source keeps the Born rule (probability equals the diagonal of the density matrix of eq. (3.5)) as a postulate; it is not derived from the classical construction.

Imported by the source itself.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#caw-born-rule-retained)

### CAW-BELL-SPINOR-DETECTOR

`REFUTED`

The source states that the classical correlation of two spinning particles is exactly -n1.n2 when Bell's binary detectors are replaced by a classical spinor detector pair. Any model whose two local readouts are numbers in [-1, 1] determined by the local setting and a shared variable with a nonnegative distribution has |CHSH| <= 2, while -n1.n2 reaches 2 sqrt 2 at the standard settings. The detector of eq. (4.31) returns a spinor, not a number, and the source's correlation (4.27) is the inner product of the two readouts, which is not an average of products of local outcomes; so it does not give a local model of the +-1 records the experiments report.

The bound and the 2 sqrt 2 witness are proved in Lean (existing module); the reading of eqs. (4.26)-(4.31) as a vector-valued readout is prose.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#caw-bell-spinor-detector)

### CAW-RELATIVISTIC-EXTENSIONS

`OPEN`

The source uses Lemma 3.1 in its Klein-Gordon, Pauli, Dirac and Maxwell constructions. Open: state the residual identity, hypotheses and exactness criterion separately for each equation, then assess the stated construction. The nonrelativistic identity alone does not decide these relativistic claims.

No complete relativistic construction or corresponding residual criterion has been checked here. No failure or success verdict is inferred from the nonrelativistic Gaussian.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#caw-relativistic-extensions)

### CAW-QUANTIZATION-AND-COULOMB

`OPEN`

Open: check whether Lemma 3.4 (periodic-branch quantization) alone yields the oscillator spectrum hbar omega (k + N/2) and the hydrogen spectrum. In the source the oscillator eigenfunctions come from the Taylor expansion of Feynman's Gaussian kernel and the hydrogen case from the Duru-Kleinert time reparametrization with Kustaanheimo-Stiefel quaternion coordinates; both are imported exact results for quadratic actions. A planning review found that the rule of Lemma 3.4 as applied on p. 13 (omega = G/(hbar k)) with the fixed-energy relation E = -2 M omega^2 gives a level four times deeper than the hydrogen ground level at k = 1, and that p. 14 uses omega = G/(2 hbar k), a factor 2 apart; these findings are not yet rechecked here.

Imported structure: Feynman Gaussian kernel expansion; Duru-Kleinert transformation.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#caw-quantization-and-coulomb)

### CAW-BOX-EXAMPLE-REFLECTION-SIGN

`REFUTED`

In Example 3.7 the four reflection branches (x - x0, x + x0, 2L - (x + x0), 2L - (x - x0)) carry the same constant amplitude sqrt(2/L)/(2i), and the sum is printed as sqrt(2/L) sum_k exp(-i E_k t/hbar) sin(pi k x0/L) sin(pi k x/L). With pL/hbar = pi k, equal amplitudes give 4 cos(pi k x/L) cos(pi k x0/L) instead, which does not vanish at the walls; the printed sin * sin needs a factor -1 per wall reflection, a boundary condition the source does not state.

Each branch wave is exact (constant amplitude); the failure is in the branch weights of the sum, which the construction does not supply.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#caw-box-example-reflection-sign)

### CAW-SOURCE-EXCHANGE-2026

`SOURCE_RECORD`

The published exchange on the source, recorded separately and by version; neither side's assertions are adopted. (1) G. Vattay, "Comment on 'On computing quantum waves exactly from classical action'", arXiv:2605.02621 v1 (2026-05-04): the derivation neglects the spatial derivatives of the amplitude and so omits the quantum potential; the equivalence is the standard semiclassical approximation; the examples either have vanishing quantum potential by their geometry or import quantum eigenfunctions through the initial conditions. (2) W. Lohmiller and J.-J. Slotine, "Interpreting Bohm-like quantum potentials in 'Computing quantum waves exactly from classical action'", arXiv:2605.20443 (v1 2026-05-19; v5 2026-09-20): the vanishing Bohm-like term is claimed for the density propagated by a point-source kernel, not for the superposed wave, which has nonzero quantum potential; harmonicity of the propagated square-root density is stated as an assumption; a time rescaling may be required to obtain it, computed in closed form for the hydrogen atom. (3) G. Vattay, reply to (2), arXiv:2606.05197 v1 (2026-05-22): the rescaling of (2) uses a position-dependent time t'(x,t) with sqrt(rho) = R(t'(x,t)); by the multivariable chain rule Lap R(t') = R''(t') |grad t'|^2 + R'(t') Lap t' (its eq. 2), which need not vanish for position-dependent t'; this is a generic possibility, not a consequence of grad t' != 0 alone; the framework is the Van Vleck propagator, which it says is exact only for at most quadratic Hamiltonians (asserted, no reference given). (4) Lohmiller and Slotine, reply to (3), opening arXiv:2605.20443 v5: (3) confuses the time-dependent kernel computation with the Duru-Kleinert time-independent eigenwave equivalence, a fixed-energy stationary mapping (cited, not re-derived) with eigenwaves psi_k(q,t) = exp(-i E_k t/hbar) Psi_k(q); since the eigenwave does not depend on t', no chain rule in t'(q,t) arises and the density R(t'(q,t)) of (3) is not used; a harmonic time scaling is said always to exist (cited to Nash, not proved there), with proofs deferred to arXiv:2609.14480. (5) Lohmiller and Slotine, "Exact computation of quantum wave functions for nonlinear potentials", arXiv:2609.14480 v2 (2026-10-25): its abstract states that the earlier method requires the propagated classical square-root density along each stationary action path to be harmonic, with residual Bohm-like potentials otherwise to be removed by a time rescaling; it replaces the Hamilton-Jacobi equation by one with an added second-derivative term (its eq. 5, coefficient hbar/2m), with wave branches psi_j = exp(i phi_j/hbar); it notes that this equation is equivalent to the Schrodinger equation through a known inverse Hopf-Cole transformation; it reads the added term as the volumetric stress of a classical continuum, with real paths for an imaginary stationary action; it asserts that the Bohm potential is always zero in its Theorem 2 and that the construction differs from the Madelung form; it gives an eigenvalue procedure (its Theorem 3) and examples (a relativistic propagator, the harmonic oscillator, a nonlinear pendulum, two slits).

Record only. CAW-KERNEL-RESTRICTED-CLAIM states what the restricted reading would need, in the stationary form of (4) as well as the time-dependent form of (3); CAW-KERNEL-PROPAGATOR-EQUIVALENCE states what a kernel must satisfy to be the Schrodinger propagator.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#caw-source-exchange-2026)

### CAW-KERNEL-RESTRICTED-CLAIM

`OPEN`

The September 2026 reply (arXiv:2605.20443v5) distinguishes classical distributional kernel branches from general waves formed by integration against initial data, and explicitly assumes harmonic amplitude for the former. For a branch satisfying the classical Hamilton-Jacobi and continuity equations in the original variables, CAW-EXACTNESS-IFF-HARMONIC-AMPLITUDE gives local exactness if and only if its amplitude is harmonic. A finite sum is exact if and only if its residuals sum to zero. For an amplitude R(T(x,t)), Lap R(T) = R''(T)|grad T|^2 + R'(T)Lap T; this need not vanish, but grad T != 0 alone does not imply a nonzero result. The authors instead describe the Duru-Kleinert step as a fixed-energy equivalence of stationary operators. That equivalence must be checked as stated, with measure and domain hypotheses. It does not supply the classical Hamilton-Jacobi equation for the polar phase of a final eigenfunction: the exact oscillator ground state has nonharmonic amplitude and H+Q=0 with H and Q nonzero. Consequently harmonicity is not required of a general mapped eigenwave. Open: the class of potentials with exact classical kernels, the fixed-energy operator equivalence used by the construction, and the propagator obligations of CAW-KERNEL-PROPAGATOR-EQUIVALENCE. Theorem 3.2 is not refuted by the single-branch Gaussian.

Not assessed as a general theorem: needs the stated Duru-Kleinert operator identity for the proposed nonquadratic case, its measure and domain hypotheses, justified continuous superposition, and distributional initial conditions. The later nonlinear-potential follow-up is outside this review.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#caw-kernel-restricted-claim)

### CAW-KERNEL-PROPAGATOR-EQUIVALENCE

`OPEN`

When is a kernel K(x,t;y,0) built from classical action and density the Schrodinger propagator, and not only a local solution? The obligations are: (i) (i hbar d/dt - H_x) K = 0 for t > 0; (ii) K(x,t;y,0) -> delta(x - y) as t -> 0+ in the distributional sense, with the normalization constant fixed; (iii) the composition law K(t+s) = K(t) K(s) as operators, the integral over the intermediate point included; (iv) unitarity of the evolution and the boundary conditions. Local exactness, (i) alone, is what CAW-PAPER-EXAMPLES-HARMONIC-CLASS checks for the free kernels in one, two and three dimensions and the oscillator kernel; it does not give (ii)-(iv), and a kernel can solve the equation locally without the delta initial condition or the composition law. First target: the free propagator, where normalization, composition and the distributional limit can be established independently of the classical construction. Second target: a nonquadratic potential, with no time-rescaling assumption imported.

Needs distributions (the delta limit), oscillatory Gaussian integrals for the composition law, and unitarity on L^2; none is formalized here. The classical construction in the source is local; the propagator obligations are global.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#caw-kernel-propagator-equivalence)

### VAR-BARBOUR-SMOLIN-1992-SOURCE

`SOURCE_RECORD`

Barbour and Smolin, "Extremal variety as the foundation of a cosmological quantum theory" (arXiv:hep-th/9203041, March 1992), take N elements with no coordinates, each with a view of the others; define the variety of a system as V = sum over pairs i != j of a difference D_ij between the views of i and j (eq. 1); and define dynamical systems by setting the action equal to the variety and taking states where V is, at least locally, maximal at fixed N. Models: connected graphs on N points (Sec. 4, V' = sum_i 1/R_i, eq. 5), N particles on a ring of P lattice sites (Sec. 5.1, eq. 6), a ring of P black or white sites (Sec. 5.2, V'' = 1 / sum K_ij, eq. 7), and N points in the plane (Sec. 5.3). Section 6.2 proposes continuum actions S = integral dt (T + V) (eq. 11) and S = integral dt sqrt(T') sqrt(V) (eq. 12) and conjectures non-local hidden-variable models of quantum mechanics. This node records the paper as published.

Record only. The VAR-* claim nodes state what is finite in the paper, what is shown, and what each continuum step costs.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#var-barbour-smolin-1992-source)

### VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC

`COMPUTATIONALLY_CHECKED`

For the graph model of Barbour and Smolin (Sec. 4): the m-th neighbourhood of a point i of a connected graph on N points is the graph induced on the points within m steps of i, with i marked; K_ij is the least m at which the marked neighbourhoods of i and j are not isomorphic; R_i = max over j != i of K_ij; V' = sum_i 1/R_i. Everything here is finite: the graphs on N points form a set of 2^(N(N-1)/2) elements, each K_ij is an integer at most N - 1 or undefined, and V' is an exact fraction. A connected graph is Leibnizian (every K_ij defined) if and only if its automorphism group is trivial. Proof: an automorphism sending i to j restricts to a marked isomorphism of the m-th neighbourhoods for every m, so K_ij is undefined; if no automorphism sends i to j, the (N - 1)-th neighbourhoods are the whole graph marked at i and at j and are not isomorphic, so K_ij <= N - 1. Exhaustive check for N <= 6: no connected Leibnizian graph for 2 <= N <= 5; for N = 6, 5760 labelled graphs, which is 8 unlabelled graphs; over these 8 graphs V' takes the value 4 once, 5 six times and 6 once, so the largest variety V' = 6, the bound V' <= N, is attained by exactly one graph up to isomorphism (720 labelled copies): at N = 6 maximal variety selects a unique graph.

This Python check covers N <= 6 only; N = 7 (2^21 labelled graphs) is enumerated in Rust by VAR-GRAPH-CENSUS-N7-RUST, and the equivalence for every N is in Lean in VAR-GRAPH-LEIBNIZ-IFF-TRIVIAL-AUT-LEAN, with an unbounded radius (that K_ij <= N - 1 suffices is not proved in Lean, B-FIN). The count 8 agrees with the published count of asymmetric connected graphs on six points (OEIS A124059, Supplied). Uniqueness of the maximizer is shown for N = 6 only; whether maximal variety selects a unique graph for larger N is not decided here. Corrected 2026-11-11 after review: an earlier version of this record stated that the maximum was not unique, from a check that found the largest value without counting the graphs that attain it. Barbour and Smolin count K from their own indexing; a shift of one changes the numbers, not the equivalence. The N = 6 distribution {4: 1, 5: 6, 6: 1} over 8 unlabelled graphs, with one graph at the maximum, is also asserted by a Rust test (six_points_variety_distribution_has_a_unique_maximizer, crate tfqm_variety_graph), recorded with its crate in dag/derivations/evidence/least_action/verification.json.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#var-graph-leibniz-iff-asymmetric)

### VAR-ACTION-EQUALS-VARIETY

`IMPORTED_ASSUMPTION`

Barbour and Smolin posit that the action of the system is its variety and that the state is one at which V is, at least locally, maximal at fixed N (abstract; Sec. 3). On a finite set of states a maximum always exists, so the principle needs no derivative, no stationarity condition and no limit; what it needs is the choice of V. The paper gives several inequivalent varieties (eqs. 1, 5, 6, 7) and no rule that selects one. In this repository the action is also supplied: the finite path sums TFQ-0239, TFQ-0242, TFQ-0243 take a declared discrete Lagrangian as input, and the finite cost Phi_1 is a minimum of a convex function, not a stationary point. Neither system derives the action from its primitives.

The choice of variety is an input. A derivation would have to fix D_ij (or K_ij) from declared primitives and show that the resulting extremum is unique up to the symmetry of the problem; neither the source nor this repository does this.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#var-action-equals-variety)

### VAR-BS-CONTINUUM-AND-QUANTUM-CONJECTURES

`OPEN`

Each step of Barbour and Smolin that leaves the finite models is a named admission, and none is carried out in the paper: (B1) the plane model of Sec. 5.3 uses real positions, real angles and the group U(1)^N (eq. 10); (B2) the actions of eqs. 11 and 12 need a time continuum, real positions in R^n and a kinetic energy T, none constructed from the views; (B3) low-dimensional geometry "emerges in the thermodynamic limit" (abstract): no N -> infinity limit is taken; (B4) "systems of this form ... can serve as non-local hidden variable theories for quantum mechanics" (Sec. 6.2) is stated as a conjecture; (B5) the authors call all their results preliminary (Sec. 7). The finite results of the paper are numerical: Monte Carlo on graphs up to about a thousand points, ring models enumerated exhaustively for P <= 25, a 50-point plane simulation whose figures "are not actually extremals".

Open in the source. A finite reading would replace (B2) by a finite step relation on configurations and (B3) by an explicit family indexed by N with a declared error budget; without that budget a continuum claim stops at the QM-001-C11 fence (OracleNeeded(Convergence)).

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#var-bs-continuum-and-quantum-conjectures)

### VAR-SMOLIN-2015-SOURCE

`SOURCE_RECORD`

Smolin, "Quantum mechanics and the principle of maximal variety" (arXiv:1506.02938 v1, June 2015; doi:10.1007/s10701-016-9994-x), takes an ensemble of N identical systems with configurations x_k in R^d; defines the view of i from k, V_i^k = (x_i - x_k) / D(i,k)^2 with an infrared cutoff R (eqs. 6-7), the distinctiveness I_ij (eq. 8) and the variety V (eq. 9); posits the potential energy U_V = -(hbar^2/8m) V (eq. 10); and states that in the limit N -> infinity the variety becomes (hbar^2/8m) times the integral of rho (grad rho / rho)^2 plus O(N^(-2/d)) (eq. 31), whose variation is Bohm's quantum potential (eq. 52), so that with Psi = sqrt(rho) exp(iS/hbar) the Hamilton-Jacobi and continuity equations are the real and imaginary parts of the Schrodinger equation (eqs. 50-54). It predicts nonlinear corrections at finite N (eqs. 32, 57-62) and a test with systems that have no natural copies. This node records the paper as published.

Record only. The VAR-* claim nodes state what holds exactly, what each continuum step costs, and what is assumed.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#var-smolin-2015-source)

### VAR-FISHER-VARIATION-IS-BOHM-POTENTIAL

`COMPUTATIONALLY_CHECKED`

In one, two and three dimensions: (1) the Euler-Lagrange derivative with respect to rho of (hbar^2/8m) (grad rho)^2 / rho is Q = -(hbar^2/2m) Lap sqrt(rho) / sqrt(rho), so the coefficients 1/8 of Smolin eq. 31 and 1/2 of eq. 52 agree; (2) with a = sqrt(rho), the Schrodinger residual of a exp(iS/hbar), divided by the phase, is -a times the Hamilton-Jacobi residual with Q added plus (i hbar / 2a) times the continuity residual, so the wave is exact when both equations hold with Q; (3) without Q the residual is -Q a. Item (3) is the same term as CAW-SCHRODINGER-RESIDUAL-IDENTITY: the classical-action construction of Lohmiller and Slotine omits exactly the term that the large-N variety supplies. The two papers meet at one identity: one sets Q to zero by assuming Lap sqrt(rho) = 0, the other produces Q from a limit of a finite sum.

Checks the continuum identities only; it says nothing about whether the finite variety of eq. 9 tends to the Fisher term. That limit is VAR-SMOLIN-LARGE-N-ADMISSIONS. The items are in Lean in part, in a ring with derivations where rho = a*a has an inverse (so rho has no zeros), with the Euler-Lagrange expression written out by hand: item (1) as the ring identity fisherEL = -4 k Lap(a) ai in one, two and three dimensions (VAR-FISHER-EL-IS-Q-LEAN; the agreement of the coefficients 1/8 and 1/2 is arithmetic outside Lean); item (2) only as the implication that the wave is exact when both equations hold with Q, and item (3) as the residual -2 fisherEL (a E) under the classical equations, both in one and three dimensions only (VAR-WAVE-EXACT-WITH-Q-LEAN). A Rust test file (code/rust/src/variety_fisher/tests/fisher_q_identities.rs) checks items (1) to (3) exactly, as polynomial identities, on 216 listed polynomial instances in one, two and three dimensions (plus stationary ones), with controls that must fail; these are instances, not a proof for all functions, and the expected sides are written from the same formulas as the SymPy check, so the Rust test is a second implementation, not an independent derivation.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#var-fisher-variation-is-bohm-potential)

### VAR-SMOLIN-LARGE-N-ADMISSIONS

`OPEN`

The passage from the finite variety of eq. 9 to the Fisher term of eq. 31 uses these admissions, each named so that it can be paid or refused: (S1) configurations in R^d, not a finite set; (S2) sums over the N systems become integrals against a density rho as N -> infinity (eq. 22); (S3) rho exists and is smooth enough for a second-order Taylor expansion on the scale a (eq. 28); (S4) the short-distance cutoff a(z) = (N rho(z))^(-1/d) from nearest-neighbour spacing (eqs. 24-25); (S5) N -> infinity with r' = N^(1/d) R held fixed (eq. 26); (S6) total derivatives and O(N^(-2/d)) terms dropped (eqs. 30-31); (S7) adjustable normalisations Z, Z_V, Z_KE, Z_0 (eqs. 23, 29, 38, 47); (S8) the constant A and hbar inserted so that the prefactor is hbar^2/8m (eqs. 10, 16); (S9) the phase bridge, in four parts: (S9a) a continuous phase w(x) interpolating the N phases w_k (eq. 33); (S9b) S is defined only modulo 2 pi hbar (eq. 16), so a branch of S = -i hbar log w must be chosen on each region where S is used; (S9c) U(1) winding: around every closed loop the phase changes by an integer multiple of 2 pi hbar, and that integrality is the Takabayashi-Wallstrom condition the source notes in Sec. 2.1, which the hydrodynamic equations alone do not impose; (S9d) the momentum p = grad S (eq. 13) needs S differentiable, which fails where rho = 0, so those points are excluded from the region and the exclusion must be stated; (S10) the density of one subsystem converges to the ensemble density, which the paper says "has not been shown" (eq. 55). No error bound is given for any step.

Eqs. 31-32 state an asymptotic rate (corrections of order N^(-2/d)) but no certified finite-N bound with constants and conditions. The quantity to certify is not the raw variety against the Fisher term: by eq. 30 the raw variety is a constant 1/R^2 term minus the Fisher term plus corrections, and the Fisher term enters with a positive sign only in the potential energy U_V = -(hbar^2/8m) V (eqs. 10, 31) after the constant is removed. A certificate would bound, for each N, |-(hbar^2/8m) (Z_V(N) V_N - C_R) - (hbar^2/8m) integral (grad rho)^2 / rho| with every ingredient declared: the normalization Z_V(N) (eq. 29), the subtracted constant C_R, the map from configurations to rho (S4), the cutoff scaling r' (S5), and the boundary and support hypotheses under which total derivatives are dropped (S6). Without such a bound the continuum claim terminalizes at the QM-001-C11 fence as OracleNeeded(Convergence). First target: d = 1, a declared family of rational configurations, where V_N is an exact fraction. Revised 2026-11-11 after review: an earlier version compared V_N with the Fisher term directly.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#var-smolin-large-n-admissions)

### VAR-SMOLIN-BORN-BY-IDENTIFICATION

`IMPORTED_ASSUMPTION`

The ensemble density rho is identified as the probability density of configurations in the limit N -> infinity (eq. 22) and the wave is defined as Psi = sqrt(rho) exp(iS/hbar) (eq. 53), so |Psi|^2 = rho holds by construction; the Born rule is not derived. The convergence of a single subsystem's density to rho (eq. 55) is stated as not shown.

Imported by the source. In the classical-action paper the rule is a postulate (CAW-BORN-RULE-RETAINED), and in this repository the route to the Born form is conditional (FQ-GAP-BORN-UNIQUENESS-GLEASON). In all three the Born weights are an input, not an output of the primitives.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#var-smolin-born-by-identification)

### VAR-SMOLIN-FINITE-N-DEPARTURES

`OPEN`

The source states that for N = 1 the dynamics is classical, for N = 2 there is no quantum potential because it is a three-body interaction, and from N = 3 the quantum potential enters; the leading correction is of order N^(-2/d) (eq. 32), giving nonlinear Schrodinger and Hamilton-Jacobi equations (eqs. 57-59) with an energy shift estimated in eqs. 61-62 that depends on a free parameter. These are the testable finite-N claims of the source.

Open as a claim about dynamics; its finite part is decidable. Eq. 6 defines the view of i from k for k != i, and eq. 12 writes the triple interaction as a sum over distinct indices; eqs. 8-9 do not say whether the inner index k may equal i or j. Under the eq. 12 reading (k distinct from i and j) the inner sum is empty for N = 2, so V = 0 and the N = 2 sentence holds; under a reading that lets k equal i or j it need not. Eq. 56 writes the N = 3 case explicitly. Both cases are finite: with rational positions V is an exact fraction, so N = 2 and N = 3 should be exact regression fixtures under each reading, with the eq. 56 configurations as the N = 3 fixture. Revised 2026-11-11 after review: an earlier version said the check was blocked on a missing convention.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#var-smolin-finite-n-departures)

### VAR-FISHER-EL-IS-Q-LEAN

`PROVED_LEAN`

In any commutative ring with derivations (Lean core only, the setting of fm/lean/Math/Analysis/ClassicalActionWave.lean), let rho = a*a with a*ai = 1 (so rhoi = ai*ai is 1/rho) and let k be a constant (D k = 0 for each derivation D). The Euler-Lagrange expression of the Fisher density k (D rho)^2 / rho, written fisherEL D k rho rhoi = -(k (D rho)^2 rhoi^2) - D(2 k (D rho) rhoi) and summed over the derivations in two and three dimensions, equals -4 k Lap(a) ai, where Lap(a) is D D a, Dx Dx a + Dy Dy a, or Dx Dx a + Dy Dy a + Dz Dz a. With k = hbar^2/8m (Smolin eq. 31) the right side reads -(hbar^2/2m) Lap(sqrt rho)/sqrt rho, Bohm's Q of eq. 52; that reading (4 * 1/8 = 1/2) is arithmetic over the reals and is not stated in Lean, where 2 need not be invertible and Q is not defined.

F-EL (open, layer CS): fisherEL is the formula dL/drho - sum_c D_c(dL/d(D_c rho)) written out by hand; that it is the functional derivative of the integral, with boundary terms dropped, is admitted, not proved. The identification of -4 k Lap(a) ai with Q is not a Lean statement: fisher_el_eq_q, fisher_el_eq_q2, fisher_el_eq_q3 and fisher_variation_is_bohm_potential carry no hypothesis 8 k = h^2 mi, and Q needs 1/2 in the ring. F-RING (open, layer CS): sqrt(rho) and 1/rho are ring elements with supplied laws, and a*ai = 1 means rho has no zeros, so nodal states are not covered. Nothing here touches the passage from the finite variety of eq. 9 to eq. 31, which is VAR-SMOLIN-LARGE-N-ADMISSIONS. Ledger: dag/derivations/evidence/least_action/variety_fisher/admissions.json.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#var-fisher-el-is-q-lean)

### VAR-WAVE-EXACT-WITH-Q-LEAN

`PROVED_LEAN`

In the same ring setting, with I*I = -1, h*hi = 1, Dx I = Dx hi = 0, the phase laws Dt E = I hi (Dt phi) E and Dx E = I hi (Dx phi) E, a*ai = 1, Dx k = 0 and 8 k = h^2 mi: (1) if the doubled Hamilton-Jacobi residual with Q added vanishes (H + 2 fisherEL = 0) and the continuity residual vanishes, the doubled Schrodinger residual of a*E is zero; (2) if instead the classical equations hold (H = 0 and C = 0), the doubled Schrodinger residual of a*E equals -2 fisherEL (a*E), read as -2 Q a E through VAR-FISHER-EL-IS-Q-LEAN. Both are proved in one dimension and in three dimensions (constant isotropic mass). So the wave sqrt(rho) exp(i phi/hbar) is exact when Q is put back into Hamilton-Jacobi, and without it the defect is exactly -2 fisherEL (a E), the hand-written Euler-Lagrange expression of the Fisher term, the term CAW-SCHRODINGER-RESIDUAL-IDENTITY shows the classical-action construction drops.

F-EL (open, layer CS): fisherEL is the Euler-Lagrange formula written out by hand; that it is the variation of the Fisher integral is admitted (VAR-FISHER-EL-IS-Q-LEAN). Proved as implications from the stated equations, not as hypothesis-free identities. Two dimensions is not stated (it would follow from the three-dimensional theorem with a zero derivation; not written). exp(i phi/hbar) enters only through its derivative law; rho has no zeros (F-RING). Ledger: dag/derivations/evidence/least_action/variety_fisher/admissions.json.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#var-wave-exact-with-q-lean)

### CAW-LEMMA31-GAUSSIAN-COUNTEREXAMPLE-LEAN

`PROVED_LEAN`

In any commutative ring with derivations Dt, Dx, let G stand for exp(-x^2/4 sigma^2) through the law 2 Dx G = -(x si si) G, with sigma*si = 1, Dx si = 0, Dx x = 1 and Dt G = 0. Then (a) with phi = 0 and V = 0 the classical Hamilton-Jacobi and continuity residuals vanish for the amplitude G; (b) the doubled Schrodinger residual satisfies 4 S[G] = h^2 mi si^4 (x^2 - 2 sigma^2) G; (c) S[G] is not zero whenever 2 is not zero and h, m, sigma and G are invertible (h*hi = 1, m*mi = 1, G*Gi = 1). This is the first counterexample of CAW-LEMMA-3-1-AS-STATED, kernel-checked: both classical equations hold and the wave is not exact.

G-MODEL (open, layer CS): G is a ring element with the supplied derivative law; that a differential ring realizes exp(-x^2/4 sigma^2) with that law is admitted. A finite model satisfying every hypothesis is recorded in dag/derivations/overclaim/reviews/2026-11-11_least-action-mechanization.md (F_3[x]/(x^3), Dx = d/dx, Dt = 0, sigma = si = h = m = 1, G = 1 + 2x^2), so the hypotheses are consistent. The verdict concerns Lemma 3.1 as printed; Theorem 3.2 is not decided (CAW-KERNEL-RESTRICTED-CLAIM). Ledger: dag/derivations/evidence/least_action/classical_action_counterexamples/admissions.json.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#caw-lemma31-gaussian-counterexample-lean)

### CAW-LEMMA31-CONSTANT-START-LEAN

`PROVED_LEAN`

In any commutative ring with derivations Dt, Dx, with u = 1 + c x t^2, u*ui = 1, m*mi = 1, c and lambda constant, Dt t = 1, Dx t = 0, Dt x = 0, Dx x = 1, 2 m c = 3 lambda and 2 V = -2 lambda x^3 - 9 lambda^2 t^2 x^4 mi: (a) phi = lambda t x^3 and the amplitude ui satisfy the classical Hamilton-Jacobi and continuity equations; (b) with I*I = -1, h*hi = 1, Dx I = Dx hi = 0 and the phase laws for E, the doubled Schrodinger residual is S[ui E] = 2 h^2 mi c^2 t^4 ui^3 E; (c) it is not zero whenever 48 c^2 is not zero and E is invertible. This is the second counterexample of CAW-LEMMA-3-1-AS-STATED, kernel-checked. The value 18/125 at x = t = m = hbar = lambda = 1 (undoubled) follows from (b) by arithmetic and is not stated in Lean.

G-MODEL2 (open, layer CS): ui and E are ring elements with supplied laws standing for 1/(1 + c x t^2) and exp(i lambda t x^3/hbar); the region 1 + c x t^2 > 0 and the initial data a(x,0) = 1, phi(x,0) = 0 are not expressed in an abstract derivation ring. Over a ring where 48 c^2 is zero the nonzero statement can fail; over a Q-algebra it is the same as c^2 not zero, and over a field of characteristic 0 the same as c not zero. Ledger: dag/derivations/evidence/least_action/classical_action_counterexamples/admissions.json.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#caw-lemma31-constant-start-lean)

### VAR-GRAPH-LEIBNIZ-IFF-TRIVIAL-AUT-LEAN

`PROVED_LEAN`

In Lean core, a graph on N points is a symmetric irreflexive Boolean adjacency on Fin N. Within g m i v says v is reached from i in at most m steps; Indiff g m i j says the radius-m neighbourhoods of i and j, marked at i and j, are isomorphic (a map f with f i = j, an inverse h on those point sets, adjacency preserved both ways); Leibnizian g says every two distinct points fail Indiff at some radius; IsAut g s t says s is a bijection with inverse t preserving adjacency both ways. For every N and every connected graph g: Leibnizian g holds if and only if every automorphism s fixes every point (leibnizian_iff_trivial_automorphisms). On the way: Indiff g 0 i j always holds, so every K_ij and every R_i is at least 1 (indiff_zero, k_ge_one, r_ge_one); an automorphism sending i to j gives Indiff at every radius (automorphism_indiff); on a connected graph, Indiff at every radius gives an automorphism sending i to j (aut_of_indiff_all). This is the equivalence of VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC, kernel-checked for every N where the enumeration covered N <= 6.

B-FIN (open, finite): that indiscernibility at every radius is the same as at radius N - 1 (K_ij <= N - 1 or undefined) is not proved; the Lean equivalence uses an unbounded radius. VARIETY-SUM (open, finite): V' = sum_i 1/R_i <= N as a rational sum is not stated; only R_i >= 1. The definitions follow the check script (dag/derivations/20_continuum_interface/checks/var-graph-leibniz-iff-asymmetric.py); the neighbourhood is the adjacency of g restricted to the Within set, not a separately built graph. Ledger: dag/derivations/evidence/least_action/variety_graph_lean/admissions.json.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#var-graph-leibniz-iff-trivial-aut-lean)

### VAR-GRAPH-NO-CONNECTED-LEIBNIZIAN-2-TO-4-LEAN

`PROVED_LEAN`

With the definitions of VAR-GRAPH-LEIBNIZ-IFF-TRIVIAL-AUT-LEAN: no connected graph on 2, 3 or 4 points is Leibnizian (no_connected_leibnizian_2, _3, _4). The proof runs a Boolean search checkAll N over every Boolean adjacency table on N points, keeping the symmetric, irreflexive ones that pass a cut test (every nonempty proper point set has an edge leaving it), and looks for an automorphism table that moves a point; checkAll_sound states that checkAll N = true gives every connected graph on N points a nontrivial automorphism, and checkAll 2, 3, 4 = true are evaluated by the kernel (decide +kernel, no native_decide). Witnesses that the definitions are not vacuous: K_01 = 1 on the path on three points (path3_K01); the six-point graph with edges 02 03 05 12 14 23 (mask 694 of the check script) is connected and Leibnizian from the definitions, with K_02 = 2, K_13 = 1 and R_0 = 2 (gk2_connected, gk2_leibnizian, gk2_K02, gk2_K13, gk2_R0).

B-N5 (open, finite): N = 5 is not decided in Lean. B-N6-COUNT and B-N6-MAXV (open, finite): the N = 6 count (8 unlabelled, 5760 labelled) and the largest V' = 6 are not proved in Lean; they rest on the exact enumerations (Python for N <= 6, Rust for N <= 7 in VAR-GRAPH-CENSUS-N7-RUST). Ledger: dag/derivations/evidence/least_action/variety_graph_lean/admissions.json.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#var-graph-no-connected-leibnizian-2-to-4-lean)

### VAR-GRAPH-CENSUS-N7-RUST

`COMPUTATIONALLY_CHECKED`

An exact Rust enumeration (integers and exact fractions, no floating point) of every labelled graph on N points for 2 <= N <= 7, with the definitions of VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC. For N <= 6 its printed output is byte-identical to the output of dag/derivations/20_continuum_interface/checks/var-graph-leibniz-iff-asymmetric.py. For N = 7: 2,097,152 labelled graphs; 1,866,256 connected; 725,760 connected Leibnizian graphs, and in each of them the automorphism group is trivial, so Leibnizian and asymmetric coincide on every connected seven-point graph; these are 144 unlabelled graphs; the largest variety is V' = 7, the bound V' <= N; the V' values over the 144 unlabelled graphs are 19/6 once, 11/3 twice, 4 four times, 9/2 seven times, 5 twenty-nine times, 11/2 fourteen times, 6 sixty-two times and 7 twenty-five times.

Exact enumeration for N <= 7 only; nothing about N = 8 or the large-N regime. The equivalence for every N is VAR-GRAPH-LEIBNIZ-IFF-TRIVIAL-AUT-LEAN; the counts themselves are not proved in Lean. At N = 7 the maximum V' = 7 is the trivial bound N and is attained by 25 unlabelled graphs, so at N = 7 maximal variety does not pick out one graph; at N = 6 the maximum V' = 6 is attained by one unlabelled graph (VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC). Whether a unique maximizer recurs for larger N is not decided. The overclaim scanner checks this node against its Rust run record, dag/derivations/evidence/least_action/verification.json.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#var-graph-census-n7-rust)

### VAR-SMOLIN-FINITE-VARIETY-READINGS-RUST

`COMPUTATIONALLY_CHECKED`

An exact Rust engine (rational arithmetic, no floating point) computes V/A of eq. 9 of arXiv:1506.02938v1 for N points on a line with rational coordinates, with the views of eq. 6, under three readings of the k-range of the inner sum (K1: k differs from i and j, as in eq. 12; K2: k may equal i or j and the undefined view is dropped; K3: every k, the undefined view set to 0) and three cutoff settings (Theta(0) = 0, Theta(0) = 1, and R = infinity). K2 and K3 give the same value in every setting (dropping the undefined view and setting it to 0 give the same squared term), so the nine settings are six distinct ones. (1) N = 1: V/A = 0 in every setting. (2) N = 2: under K1, V/A = 0 for every distance D and cutoff, so the sentence 'A single pair would have no quantum potential, as that is a three body interaction' holds; under K2 and K3, V/A = 1/(2 D^2) at distance D below R, so it does not hold. (3) N = 3: V/A varies with the positions in all nine settings. (4) At R = infinity, V/A under K1 is 4(N-2)/N^3 times the sum over i < j of 1/D_ij^2, and under K2 and K3 it is 4(N-1)/N^3 times the same sum; for the uniform family x_k = k/N under K1 this is 4(N-2)/N times the sum over m = 1..N-1 of (N-m)/m^2, at least 4(N-1)(N-2)/N (its m = 1 term). These are hand identities (the cancellation 1/((a-b)(a-c)) + 1/((b-c)(b-a)) + 1/((c-a)(c-b)) = 0 removes every three-point cross term), checked exactly on random rational configurations for N = 2..14 and, for the uniform family, for N <= 24 and N = 32, 64, 100, 200. (5) For a uniform family and the family of quantiles of rho = 1/(2 sqrt x) on [1, 4] (Fisher integral 7/96), at N = 8, 16, ..., 512 and three scalings of R: in all 30 series (17 of them with distinct values: K2 and K3 agree throughout, and some cutoff settings coincide) V_N/A increases strictly at every step, V_512/V_256 lies strictly between 3/2 and 5/2, and the difference from the leading terms of eq. 30 is larger in size at N = 512 than at N = 8. With A independent of N, no tabulated series approaches the eq. 30 bracket. (6) Eq. 56 as transcribed does not equal V/A at N = 3; read with every term squared and every sign plus it equals (27/2) V/A under K1 at R = infinity on the printed configurations.

Items (1), (3), (5) and (6) are exact computations on the listed configurations and N; items (2) and (4) are hand identities checked exactly on listed cases (under K1 at N = 2 the inner sum is empty); nothing here bounds, for any N, the renormalised gap |-(hbar^2/8m)(Z_V(N) V_N - C_R) - (hbar^2/8m) integral (grad rho)^2/rho| of VAR-SMOLIN-LARGE-N-ADMISSIONS, gives a rate or takes a limit; the gap of V_N/A to the eq. 30 bracket in the table is an observation on the raw variety, not that target (S-GAP and S-QP-IDENT, layer CS_Q, OracleNeeded(Convergence); S-ASYM, the limit (V/A)/N -> 2 pi^2/3, layer CS, open). The readings K1-K3 and the cutoff value Theta(0) are not fixed by the source (S-K, S-CUT, S-THETA); eq. 7 as printed cannot make a view infinite beyond R (S-EQ7); the constant A is not given (S-A), and eq. 4 and eq. 9 normalise differently (S-EQ4-EQ9). Whether the varying N = 3 term is Bohm's quantum potential is not decided. The families are declared by this package, not by the source (S-FAMILIES). The overclaim scanner checks this node against its Rust run record, dag/derivations/evidence/least_action/verification.json. Ledger: dag/derivations/evidence/least_action/variety_fisher_engine/admissions.json.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#var-smolin-finite-variety-readings-rust)

### VAR-LEAST-ACTION-ADMISSION-LEDGER

`OPEN`

The steps that the Lean and Rust packages for Barbour and Smolin 1992 and Smolin 2015 do not prove are rows in four ledgers, with a CODA layer (null when the step stays finite; CS for a continuum step stated symbolically; CS_Q for a continuum step that would carry the quantum reading) and a mark. Layer CS, open: F-EL (the hand-written Euler-Lagrange expression is the functional derivative of the integral, boundary terms dropped), F-RING (sqrt rho, 1/rho and the phase are ring elements with supplied laws, so rho has no zeros), S-RSCALE (R = r'/N with a declared r'), S-FAMILIES (the two configuration families are declared here, not by the source), S-BOUNDARY (the Fisher integral is taken between the end points of the support), S-EQ30 (V_N/A compared with the eq. 30 bracket as printed, an observation on the raw variety), S-ASYM (the limit (V/A)/N -> 2 pi^2/3). Layer CS, paid by a hand proof only: S-INT (the Fisher integral of the declared density is 7/96). Layer CS_Q, OracleNeeded(Convergence): S-GAP (no bound, for any N, on the renormalised gap |-(hbar^2/8m)(Z_V(N) V_N - C_R) - (hbar^2/8m) integral (grad rho)^2/rho| with Z_V(N), C_R, the map to rho, the cutoff scaling and the boundary hypotheses declared) and S-QP-IDENT (that the finite N = 3 variety is Bohm's quantum potential). Finite and open: B-FIN (indiscernible at every radius iff at radius N - 1), B-N5, B-N6-COUNT, B-N6-MAXV and VARIETY-SUM (not proved in Lean), S-EQ7, S-THETA, S-A, S-EQ4-EQ9 and S-EQ56 (points the source leaves undecided). Finite and paid by exact computation: B-N7, the readings S-K-K1, S-K-K2, S-K-K3 and S-CUT-C0, S-CUT-C1, S-CUT-INF, S-D1 and S-COINCIDENT. No row has layer Q. Two further limits are stated on the nodes, not as ledger rows: the two-dimensional wave theorem is not written (VAR-WAVE-EXACT-WITH-Q-LEAN), and reading -4 k Lap(a) ai as Q needs 1/2 in the ring (VAR-FISHER-EL-IS-Q-LEAN).

Open by construction: this node lists what remains to be paid. The first continuum price is S-GAP: a bound, for each finite N and a declared family, on |-(hbar^2/8m)(Z_V(N) V_N - C_R) - (hbar^2/8m) integral (grad rho)^2/rho|, with the normalisation Z_V(N) (eq. 29), the subtracted constant C_R, the map from the configurations to rho, the cutoff scaling r' and the boundary and support hypotheses all declared (VAR-SMOLIN-LARGE-N-ADMISSIONS). The raw comparison does not do: by eq. 30 the raw variety is a constant 1/R^2 term minus the Fisher term plus corrections, and on the families computed so far, with A independent of N, V_N/A grows with N and no tabulated series approaches the eq. 30 bracket (VAR-SMOLIN-FINITE-VARIETY-READINGS-RUST; S-A, S-EQ30).

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#var-least-action-admission-ledger)

### CAW-RESIDUAL-ENGINE-RUST

`COMPUTATIONALLY_CHECKED`

An exact Rust engine (Laurent polynomials with rational coefficients, no floating point) presents each case of the classical-action construction of Lohmiller and Slotine (Proc. R. Soc. A, 2026) by generators, a derivation table and relations, and decides whether the doubled Schrodinger residual 2 S[a e^{i phi/hbar}] / e^{i phi/hbar}, with S[psi] = i hbar psi_t + (hbar^2/2m) Lap psi - V psi, reduces to zero under the relations. It reproduces the verdicts of the twelve symbolic checks of the existing Python reference that it ports. Reduced to zero: point_source_1d, point_hole_3d, constant_amplitude_1d, oscillator_point_source_1d, free_kernel_2d, and cubic_potential_exact_branch_2d. Not reduced to zero, each with a rational witness point on the intended function where the residual is nonzero: gaussian_ensemble_at_rest, gaussian_ensemble_fixed_momentum, stationary_outgoing_radial_2d and constant_start_classical_evolution. The constant-start residual at x = t = m = hbar = lambda = 1 is 18/125 (undoubled), and two branches that satisfy both classical equations but are not exact (a = 2 + cos x and a = 2 - cos x, phi = 0, V = 0) have Schrodinger residuals that cancel in their sum. A resource limit or an arithmetic overflow is never reported as a verdict.

E-PRES (open, layer CS): each case is a presentation, not the function itself; that the presentation is realized by the intended function is admitted, so 'reduces to zero' means zero in every realization of the presentation, and 'not reduced to zero' means nonzero only through the witness point and E-PRES. The rule-order check is not a termination proof; termination comes from the step limit and the work budget. E-NOTPORTED (scope, open): 15 of the 27 Python checks are not ported (arbitrary-function identities, the path-integral densities, the time chain rule, the spreading Gaussian, the step barrier, the equal-amplitude and reflection-sign checks of Example 3.7 and the quaternion checks); their verdicts rest on the Python reference alone. The overclaim scanner checks this node against its Rust run record, dag/derivations/evidence/least_action/verification.json. Ledger: dag/derivations/evidence/least_action/classical_action_wave_engine/admissions.json.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#caw-residual-engine-rust)

### CAW-LEAST-ACTION-ADMISSION-LEDGER

`OPEN`

The steps that the new Lean and Rust packages for the classical-action construction of Lohmiller and Slotine do not prove are rows in two ledgers, with a CODA layer (null when the step stays finite; CS for a continuum step stated symbolically; CS_Q for a continuum step that would carry the quantum reading) and a mark. Layer CS, open: G-MODEL (a differential ring realizes exp(-x^2/4 sigma^2) with the supplied derivative law), G-MODEL2 (a differential ring realizes the constant-start data 1/(1 + c x t^2) and its phase factor exp(i lambda t x^3/hbar) through their derivative laws; the region 1 + c x t^2 > 0 and the initial data a(x,0) = 1, phi(x,0) = 0 are not expressed in the ring, as CAW-LEMMA31-CONSTANT-START-LEAN states), and E-PRES (each Rust case is realized by its intended function). Finite and open: E-NOTPORTED (15 of the 27 Python checks are not ported to Rust). No row is paid, and no row has layer CS_Q or Q.

Open by construction: this node lists what remains to be paid. Paying G-MODEL, G-MODEL2 and E-PRES means exhibiting the realization (a differential ring of functions on a declared region with the stated laws), which is a continuum step at layer CS. The older open nodes of this construction (CAW-KERNEL-RESTRICTED-CLAIM, CAW-KERNEL-PROPAGATOR-EQUIVALENCE, CAW-RELATIVISTIC-EXTENSIONS, CAW-QUANTIZATION-AND-COULOMB) are not repriced here.

[Source ledger entry](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/atlas_claim_ledger.md#caw-least-action-admission-ledger)
