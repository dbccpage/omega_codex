# The next 25 verified derivations

The attachment’s ready queue starts this batch at `OWE-3069`. Of 26 rows through `OWE-3094`, 25 have results below. The next row is `OWE-3095`. Each result has a new DAG owner. Three obligations meet the native Lean discharge rule. The other 22 retain their open native-proof status.

The native Lean 4.33.0 receipt covers nine declarations, including four proof helpers. Their only reported dependencies are `propext` and `Quot.sound`. The four declarations used from the two original-host Lean builds each report `Classical.choice`, `Quot.sound` and `propext`. The local Rust run executed 66 tests. The finite canonical-key comparisons were rerun from pinned Python sources.

[Machine-readable ledger](verified_results.json) · [Native Lean receipt](ReadyFollowup.json) · [Canonical-key census](iso_replay.json)

## OWE-3069 · Majorana braid action

Conjugation by an adjacent braid sends its two Clifford generators to a signed transposition and fixes every other generator. Multiplication composes these signed permutations. The two three-letter words act identically on the three affected generators, and generators with disjoint supports commute. The exact checker compares every generator and inverse with Fock conjugation on 1–3 sites and checks the braid relations on 3–10 modes.

DAG owner `DER-16351`. Queue inputs `DER-261`. Exact Rust checks. [braid_action.rs](../../../../code/rust/src/tfqm_import/engine/engine_majorana/src/braid_action.rs) · [ready_followup.rs](../../../../code/rust/tfqm/tests/ready_followup.rs) (`braid::tests::yang_baxter_far_commutativity_inverse_and_parity`, `braid::tests::sparse_action_matches_fock_adjoint_for_each_generator_and_inverse`).

## OWE-3070 · Cellular cohomology coordinates

For cellular coboundaries over GF(2), start with independent columns spanning im(d₀) and extend them by independent vectors from ker(d₁). The added vectors descend to a basis of H¹. Eliminating a closed cochain in that combined basis gives unique quotient coordinates. Adding a coboundary changes only the first coordinates. The checks cover closed representatives, additivity, an open cochain and exhaustive small cosets.

DAG owner `DER-16352`. Queue inputs `DER-254`. Exact Rust checks. [harmonic.rs](../../../../code/rust/src/tfqm_import/engine/engine_majorana/src/harmonic.rs) · [ready_followup.rs](../../../../code/rust/tfqm/tests/ready_followup.rs) (`harmonic::tests::class_coordinates_are_a_homomorphism`, `harmonic::tests::h1_generators_are_closed_and_not_exact`).

## OWE-3071 · Least nonzero cocycle weight

Use rectangular square-cell grids and count the edges with coefficient one. Summing face equations between parallel periodic loops makes their GF(2) periods equal. A nonzero period forces at least one occupied edge on each disjoint parallel loop. A transverse seam crosses each loop once and is closed. The two torus directions give least nonzero weight min(rows, cols). The cylinder has only the horizontal period and rows + 1 disjoint rings, so its least weight is rows + 1. The exact coset search checks four tori and three cylinders.

DAG owner `DER-16353`. Queue inputs `DER-254`. Exact Rust checks. [harmonic.rs](../../../../code/rust/src/tfqm_import/engine/engine_majorana/src/harmonic.rs) · [ready_followup.rs](../../../../code/rust/tfqm/tests/ready_followup.rs) (`harmonic::tests::code_distance_is_the_topological_one`).

## OWE-3072 · Kitaev boundary modes

Expand the open-chain Hamiltonian in Majorana bilinears. At μ = 0 and t = Δ the on-site and opposite-orientation bond coefficients vanish. The surviving bonds run from mode 2j to 2j+1. Neither boundary generator occurs, so each commutes past the two factors of every bond and commutes with H. The sparse operator and its generator action agree with independently constructed Fock matrices on two and three sites. The zero wire has additional isolated modes.

DAG owner `DER-16354`. Queue inputs `DER-261`. Exact Rust checks. [sparse_kitaev.rs](../../../../code/rust/src/tfqm_import/engine/engine_majorana/src/sparse_kitaev.rs) · [ready_followup.rs](../../../../code/rust/tfqm/tests/ready_followup.rs) (`kitaev::tests::sparse_coefficients_and_generator_match_independent_fock_operator`, `kitaev::tests::sweet_spot_detuning_and_zero_wire_have_distinct_diagnostics`).

## OWE-3073 · A nonquadratic Gaussian-rational frame function

On nonzero vectors of ℚ(i)³ take f(v) = (1 + s₃(v))/3. The signed residual sums to zero on orthogonal triples and takes values −1, 0, 1, giving a nonnegative weight-one frame function. Its nine tomography values determine the candidate Hermitian form, and the residual differs on a further ray. The recorded Lean 4.35.0 build checks both nonnegativity with frame normalization and failure of every Hermitian quadratic representation.

DAG owner `DER-16355`. Queue inputs `DER-189`. Original-host Lean build, audited by source hash and theorem name. [BornGaussianTomographyReduction.lean](../../../../lean4/BornGaussianTomographyReduction.lean) · [qi3_lean_replay.json](qi3_lean_replay.json).

## OWE-3074 · Guarded schedules at capacity n − 1

For n ≥ 2, cover the schedule complex and the allowed task-permutohedron faces by the subcomplexes indexed by admissible partial orders. Their intersections exist precisely for acyclic unions and the source contracts each such intersection. The finite nerve theorem therefore identifies their homotopy types. At capacity n − 1 only the one-block ordered partition is forbidden. The allowed faces form the boundary of an (n − 1)-dimensional convex polytope, hence K(n,n − 1) ≃ S^(n − 2). The Rust control checks all block-size compositions for n = 2 through 12. The all-n proof uses the cited cover lemmas.

DAG owner `DER-16356`. Queue inputs `TFQ-0641`. Written topology proof and finite Rust controls. [guarded_schedule_topology.md](../../../../atlas/archive/070_witnessed_difference_programme/docs/01_substantiated/guarded_schedule_topology.md) · [ready_followup.rs](../../../../code/rust/tfqm/tests/ready_followup.rs) (`maximal_capacity_faces`).

## OWE-3075 · Two inequivalent Ising associators

Compare the catalog Ising associator and the level-two q-Racah associator over the same exact cyclotomic field and fusion rules. Both pass every pentagon. Six entries differ, and √2 times the vacuum-to-vacuum entry of F^{σσσ}_σ is +1 in the catalog and −1 for q-Racah. In the gauge transformation the σσ→1 factors cancel and the unit-channel factors equal one in a unit-fixing gauge. The two signs preclude such a gauge equivalence.

DAG owner `DER-16357`. Queue inputs `DER-250`. Exact Rust checks. [spin_foam.rs](../../../../code/rust/src/tfqm_import/engine/engine_general_relativity/src/spin_foam.rs) · [ready_followup.rs](../../../../code/rust/tfqm/tests/ready_followup.rs) (`ising_associators`).

## OWE-3076 · Passed over

The passage table assigns arrow 12 “DEFINITION, separately typed” and arrow 6 “DEFINITION + THEOREM”. Its separate attribution of the station names agrees with the queue. The proposed three-status classification does not reproduce the source. [Passage table](https://github.com/dbccpage/19L57G1/blob/45bb09864f9b52ed5ecf66e977ca81f0ed623de7/paper/primitive_difference_passage.md#L45-L58)

## OWE-3077 · An unbounded Bell ratio

For k ≥ 2 the smoothed Gram family gives a complete finite-dimensional quantum table with k² settings per party. Its signed extension minimizes negative mass and has strictly positive minimum. Dividing the comparison bound by that minimum gives CF/N_min ≥ 3k − 4 + 3/(k+1). Choosing k > max(C,0) + 4 gives CF/N_min > C. The archived build records both the bound and the existential theorem with their original dependencies.

DAG owner `DER-16358`. Queue inputs `DER-201`. Original-host Lean build, audited by source hash and theorem name. [CompleteQuantumUnbounded.lean](../../../../atlas/sources/cognitive_warfare/040_bell_positive_extensions_and_projection_residuals/lean4/Bell/CompleteQuantumUnbounded.lean) · [axiom_census.json](../../../../atlas/sources/cognitive_warfare/040_bell_positive_extensions_and_projection_residuals/axiom_census.json).

## OWE-3078 · Two local updates and their tapes

Each scheduled move applies a function to one component of a pair and leaves the other fixed. Induction on the schedule gives the shared-coordinate property at every consecutive pair of trace entries. Starting from (false,false), flip the first and second bits in opposite orders. Both endpoints are (true,true), while the two middle entries differ. Thus the endpoint alone cannot determine the tape.

DAG owner `DER-16359`. Queue inputs `DER-128`. Native Lean. [ReadyFollowup.lean](../../../../lean4/Reasoning/ReadyFollowup.lean) · [ReadyFollowup.json](ReadyFollowup.json).

## OWE-3079 · Canonical keys on 56,020 regimes

Enumerate well-formed dummy-token regimes with up to three data, two forms, arity two and three instances. Compare the refined key with exhaustive relabeling in both directions by grouping keys. A split or a merge gives a falsifying pair. The replay found 56,020 regimes, 5,698 classes on each side and zero falsifiers. Every output field matched the pinned record.

DAG owner `DER-16360`. Queue inputs `DER-105`. Full finite replay. [replay_census.py](replay_census.py) · [iso_replay.json](iso_replay.json).

## OWE-3080 · Canonical keys at higher arity

Repeat the partition comparison with up to three data, one form, arity three and four instances. Both partitions have 57,266 classes on 338,650 regimes with zero falsifiers. In the separate seed-42 sweep of 10,000 higher-arity cases allowing two forms, both have 4,218 classes and zero falsifiers. Exhaustiveness applies to the one-form census. The two-form extension is sampled.

DAG owner `DER-16361`. Queue inputs `DER-105`. Full finite replay. [replay_census.py](replay_census.py) · [iso_replay.json](iso_replay.json).

## OWE-3081 · A joint distribution from eight CHSH tests

For normalized, nonnegative, compatible binary 2×2 pair laws, fix y,b and put u=P(A₀=1,B_y=b), v=P(A₁=1,B_y=b), w=P(B_y=b). The triple cell is in [max(0,u+v−w), min(u,v)]. Summing the two intervals over b gives I_y for the common separator P(A₀=A₁=1). Distributing the two cross-inequalities lower(I_y) ≤ upper(I_{1−y}) over the maxima and minima gives cell positivity and the eight odd-sign CHSH inequalities. Choose a common separator, split each side and multiply the triple laws conditionally on (A₀,A₁), putting zero on a zero-mass slice. Summing out either B recovers its triple. Conversely every deterministic assignment satisfies the eight inequalities and so does every mixture. The checker reconstructs rational mixtures and produces a violated facet for each of eight PR orientations.

DAG owner `DER-16362`. Queue inputs `DER-200`. Exact Rust checks. [bell_separator_extension.rs](../../../../code/rust/src/finite_probability/bell_separator_extension.rs) · [ready_followup.rs](../../../../code/rust/tfqm/tests/ready_followup.rs) (`separator::tests::all_eight_PR_obstructions_include_nonstandard_facets`, `separator::tests::deterministic_and_non_grid_pair_mixtures_extend`).

## OWE-3082 · An exact certificate for the L¹ hull defect

Take c ≥ 0 with Σcᵢ=1, generators gᵢ, target e and residual r=e−Gc. If ‖y‖∞≤1 and y·gᵢ+z≤0 for all i, weighting by any simplex vector c′ gives y·e+z ≤ y·(e−Gc′) ≤ ‖e−Gc′‖₁. Equality at c certifies the minimum. The Rust test verifies a positive-defect receipt and rejects a changed dual offset.

DAG owner `DER-16363`. Queue inputs `DER-201`. Exact Rust checks. [lp.rs](../../../../code/rust/src/engine_sheaf_theory/src/empirical_presheaf/lp.rs) · [ready_followup.rs](../../../../code/rust/tfqm/tests/ready_followup.rs) (`hull_and_packing`).

## OWE-3083 · A packing certificate for the noncontextual fraction

Let M record the cells hit by each deterministic assignment. For feasible b≥0, Mb≤e, and dual β≥0, Mᵀβ≥1, we have 1ᵀb ≤ βᵀMb ≤ βᵀe. Equality certifies a maximum packing and its fraction exactly. The checker verifies the primal and dual witnesses on even and odd parity models and rejects a changed objective.

DAG owner `DER-16364`. Queue inputs `DER-201`. Exact Rust checks. [model.rs](../../../../code/rust/src/engine_sheaf_theory/src/empirical_presheaf/model.rs) · [ready_followup.rs](../../../../code/rust/tfqm/tests/ready_followup.rs) (`hull_and_packing`).

## OWE-3084 · Čech defect and no-signalling

Marginal restrictions compose, so the six terms in δ¹δ⁰ cancel in pairs on every triple. The condition δ⁰e=0 says exactly that each pair of context marginals agrees on its overlap. Translation α↦α+β permutes all candidates in the quotient-distance minimum. On the oriented Bell four-cycle, sum both coordinates with cycle signs. This annihilates every coboundary by telescoping context masses and has sup norm one. On the cochain (1,1) on one edge it gives 2, attained by α=0. Rust also checks a triple with nonzero δ⁰α and a signalling input.

DAG owner `DER-16365`. Queue inputs `DER-51`. Exact Rust checks. [model.rs](../../../../code/rust/src/engine_sheaf_theory/src/empirical_presheaf/model.rs) · [ready_followup.rs](../../../../code/rust/tfqm/tests/ready_followup.rs) (`cech_coboundary`).

## OWE-3085 · All 56 binary parity cycles

A choice of x₀ forces the other bits by xᵢ₊₁=xᵢ xor tᵢ. The two arc solutions matching on the shared path glue around the closing edge exactly when xor(t)=0. In that case the two global assignments with weights ½ reproduce each uniform edge law and NCF=1. For odd parity every deterministic assignment hits a zero cell, so every feasible packing coefficient vanishes and NCF=0. The checks enumerate all 8+16+32 targets and verify the packing values.

DAG owner `DER-16366`. Queue inputs `DER-155`. Exact Rust checks. [parity.rs](../../../../code/rust/src/engine_sheaf_theory/src/empirical_presheaf/parity.rs) · [ready_followup.rs](../../../../code/rust/tfqm/tests/ready_followup.rs) (`parity_cycles`).

## OWE-3086 · Which observer terms change a PR-box receipt?

Use one claim on the PR box with parities (0,0,0,1). Each deterministic assignment violates at least one context, giving L¹ defect at least 2 by the ±1 parity functional. The uniform mixture of the eight assignments violating exactly one attains 2. On the first two contexts the uniform restricted extension is exact. The full PR box itself is no-signalling, giving defect zero for that comparison class. Doubling the norm gives 4. Keeping defect 2 and empty support, the obstruction rule and the rule “exact below 3” give different terminal verdicts. For each omitted component, these two completions disagree on a common input, so there is no single evaluation function that agrees with every completion on all claims. Individual inputs may still have invariant receipts.

DAG owner `DER-16367`. Queue inputs `DER-809`. Exact Rust checks. [model.rs](../../../../code/rust/src/engine_sheaf_theory/src/empirical_presheaf/model.rs) · [ready_followup.rs](../../../../code/rust/tfqm/tests/ready_followup.rs) (`pr_box_completions`).

## OWE-3087 · A conserved charge and a token verdict

On two states let both the transition and the relabeling swap the states. Every conserved charge takes the same value on them, including the constant-zero charge. The verdict that the first token is true distinguishes [true] from its relabeling [false]. This refutes invariance for arbitrary verdicts that can inspect internal token records.

DAG owner `DER-16368`. Queue inputs `DER-348`. Native Lean. [ReadyFollowup.lean](../../../../lean4/Reasoning/ReadyFollowup.lean) · [ReadyFollowup.json](ReadyFollowup.json).

## OWE-3088 · A divisibility obstruction to valuations

Double-count the weighted incidence of a finite context family. A natural valuation summing to one in each context would give N = Σᵣ deg(r)v(r). Every common divisor d of the degrees divides this sum. Thus d ∤ N rules out the valuation, including binary valuations. The native theorem allows any common divisor, so it applies to their gcd.

DAG owner `DER-16369`. Queue inputs `DER-116`. Native Lean. [ReadyFollowup.lean](../../../../lean4/Reasoning/ReadyFollowup.lean) · [ReadyFollowup.json](ReadyFollowup.json).

## OWE-3089 · All Cabello frame-polytope vertices

The 9×18 context incidence matrix has rank 9. Every vertex is a basic feasible solution, so solving on all 48,620 choices of nine columns, rejecting singular or inadmissible solutions and deduplicating finds all 146 vertices. Projector rank 10 determines each symmetric 4×4 representative uniquely. Exact shifted-matrix tests classify 26 with least eigenvalue −½ and 120 with least eigenvalue above −¼. All 146 have an explicit integer vector with negative quadratic form.

DAG owner `DER-16370`. Queue inputs `DER-94`. Exact Rust checks. [cabello_certificates.rs](../../../../code/rust/src/finite_probability/cabello_certificates.rs) · [ready_followup.rs](../../../../code/rust/tfqm/tests/ready_followup.rs) (`cabello_vertex_census`).

## OWE-3090 · Rational bounds on spectral entropy

For each positive probability x put z=(x−1)/(x+1). The first M≥1 terms of 2Σ z^(2j+1)/(2j+1) give s. All omitted terms are nonpositive and their absolute sum is bounded by T=2|z|^(2M+1)/((2M+1)(1−z²)). Hence −Σxs ≤ S ≤ −Σxs+ΣxT. A zero mass contributes zero. Exact power sums give purity Σx², equal to one exactly for a point mass of a normalized nonnegative spectrum.

DAG owner `DER-16371`. Queue inputs `DER-179`. Exact Rust checks. [entropy_exact.rs](../../../../code/rust/src/finite_probability/entropy_exact.rs) · [ready_followup.rs](../../../../code/rust/tfqm/tests/ready_followup.rs) (`entropy::tests::natural_log_half_is_between_two_thirds_and_one`).

## OWE-3091 · Exact prime-log entropy forms

Write each positive rational as a quotient of products of primes. Taking logs and collecting rational weights gives canonical finite Shannon, relative, integer-order Rényi, min, joint, conditional and total-correlation expressions. The order-one Rényi case uses Shannon and relative entropy is infinite when a positive mass meets zero in the reference law. Clearing denominators in a putative zero linear combination and exponentiating gives equal prime products, forcing every coefficient to vanish. Rational enclosures certify signs when separated. An exhausted comparison budget returns SignUndecided.

DAG owner `DER-16372`. Queue inputs `DER-179`. Exact Rust checks. [log_form.rs](../../../../code/rust/src/finite_probability/log_form.rs) · [ready_followup.rs](../../../../code/rust/tfqm/tests/ready_followup.rs) (`logs::tests::renyi_forms_have_their_hand_values_and_the_expected_special_cases`, `logs::tests::relative_entropy_has_its_hand_value_vanishes_on_equal_distributions_and_refuses_infinity`).

## OWE-3092 · The realification centralizer

Solving MJ=JM in two real dimensions gives M=aI+bJ. Then M²=−I requires 2ab=0 and a²−b²=−1, hence a=0 and b=±1. In blocks, intertwining J forces the form [[P,−Q],[Q,P]], the realification of P+iQ. Block multiplication and transpose give product and adjoint preservation, multiplication by i acts as J, and the real trace is twice the real part of the complex trace. Exact checks include rectangular maps and an out-of-image matrix.

DAG owner `DER-16373`. Queue inputs `DER-262`. Exact Rust checks. [pfp_realification_j.rs](../../../../code/rust/src/finite_probability/pfp_realification_j.rs) · [ready_followup.rs](../../../../code/rust/tfqm/tests/ready_followup.rs) (`realification::tests::pfp_realification_j_multiplicative_and_intertwining_on_a_rectangular_case`).

## OWE-3093 · When a signed instrument descends

Push a normalized signed valuation forward by summing each report block. Its pushforward is a probability law exactly when all block totals are nonnegative. For a mass-preserving sum of outcome maps, evaluate a single hidden point in each source block. Its target-block row sums must agree throughout the block for each outcome and be nonnegative. Conversely these common sums define a report instrument whose total transition has row sums one. If the negative mass is N, total absolute weight is 1+2N and the triangle inequality gives |Σwf| ≤ ‖f‖∞(1+2N). The signed three-point example attains the bound and distinguishes both failure modes.

DAG owner `DER-16374`. Queue inputs `DER-263`. Exact Rust checks. [signed_representation.rs](../../../../code/rust/src/finite_probability/signed_representation.rs) · [ready_followup.rs](../../../../code/rust/tfqm/tests/ready_followup.rs) (`signed_reports`).

## OWE-3094 · Error bounds for an affine calibration chain

Write y−(ax+b)=a(t−x)+da(t−x)+da·x+db+e. The absolute bound is (|a|+α)r+α|x|+β+η when |t−x|≤r, |da|≤α, |db|≤β and |e|≤η. Induction applies this enclosure to a chain with arbitrarily correlated stage errors. A nominal update varies by Δa·x+Δb+Δa(t−x). One of t=x±r aligns the signs, giving the exact supremum |Δa·x+Δb|+|Δa|r.

DAG owner `DER-16375`. Queue inputs `DER-181`. Exact Rust checks. [affine_calibration.rs](../../../../code/rust/src/tfqm_import/engine/engine_measurement/src/affine_calibration.rs) · [ready_followup.rs](../../../../code/rust/tfqm/tests/ready_followup.rs) (`calibration::tests::correlated_sequential_realizations_inside_all_enclosures`, `calibration::tests::nominal_update_supremum_is_attained_at_an_endpoint`).

## Reproducing the checks

From the repository root, run the following commands with the pinned Rust and Lean toolchains. The final command takes a checkout of 19L57G1 at `45bb09864f9b52ed5ecf66e977ca81f0ed623de7`. It checks the original source digests before running the two censuses.

```sh
cargo test --offline --locked --manifest-path code/rust/tfqm/Cargo.toml --test ready_followup
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g08 --test test_ready_followup_evidence
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module Reasoning.ReadyFollowup --verify-receipt
python dag/derivations/integration/ready_intake_25/replay_census.py /path/to/19L57G1
```
