# Agent 3 · Twenty derivation reviews

The Agent 3 grading worksheet at `c17f0f2fc` leaves its grade column blank. These are provisional Grade 3 candidates under the repository’s roughly twelve-hour rubric for proving, replaying and registering a row. The selection uses the Agent 3 assignment, excludes its published 333-row Grade 1 worksheet and the reviewed Grade 2 packets, and groups rows with related mathematical checks. A short calculation below can settle a subclaim while formal integration still accounts for most of the effort. [Assignment](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/effort_review_4x550/agent-3.tsv) · [Grading rubric](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/effort_review_4x550/README.md)

Each heading links to the statement in the assignment snapshot and the source or proof owner that supports the review. The input IDs are those in the worksheet. For rows without a recorded input, source links identify evidence for the proposed derivation. This packet requests no changes to DAG statuses.

I ran independent integer or finite-model checks for the active-set vertex census, Cabello supports, constructor signatures, mixed-radix sections, demand cancellations, bipartite graphs and local-complementation orbits. Source inspection and algebra cover the other steps. The Rust test for OWE-4451 can be run from the repository root with `cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g05 --test test_grade3_no_signalling_vertices`. The cloud checkout failed during setup. A native run of the new test is outstanding.

## OWE-4450 · Four CHSH values

Worksheet input `DER-257`. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L87930) · [Lean CHSH theorem](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/lean4/DerivationDagQMClosure.lean#L1024) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/recovered_sources/external_sources/anomalon/lean4/quantum_mechanics/DerivationDagQMClosure.lean)

Put the four CHSH values on the same scale by comparing 25 S². For local signs, exactly one of b₀+b₁ and b₀−b₁ vanishes and the other has magnitude two. Hence S²=4 at every deterministic vertex. On the Bell pair, use Alice’s Z,X settings and Bob’s (3Z±4X)/5. The correlations give S=14/5. For dichotomic quantum observables the squared CHSH operator is 4I−[A₀,A₁]⊗[B₀,B₁]. Each commutator has norm at most two, giving S²≤8, attained by the usual 45-degree settings. The PR parity rule gives S=4. This yields 100<196<200<400. No integer squares to eight since an absolute value at most two squares to at most four and one at least three squares to at least nine.

**Formal endpoint.** The existing Lean declaration checks the signs and scaled arithmetic and quantifies the square test over `Fin 10`. Extend the integer statement by the two bounds above. Keep the Hilbert-space norm bound and the rational witness on their explicit source terms. The value 14/5 is attained under those settings and is below the unrestricted quantum ceiling.

## OWE-4451 · All 24 no-signalling vertices

Worksheet input `DER-201`. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L87955) · [Existing Lean claim](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/lean4/DerivationDagQMClosure.lean#L812) · [New rational census](../../../../code/rust/src/checks/checks_g05/tests/test_grade3_no_signalling_vertices.rs) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/recovered_sources/external_sources/anomalon/lean4/quantum_mechanics/DerivationDagQMClosure.lean)

Use eight coordinates aₓ=P(A=1|x), bᵧ=P(B=1|y) and cₓᵧ=P(1,1|x,y). The four probabilities at each setting are c, a−c, b−c and 1−a−b+c. Their nonnegativity gives sixteen inequalities and enforces normalization and no-signalling. The uniform point has strict slack everywhere, so the polytope has dimension eight. At a vertex the active normals span eight dimensions, since otherwise one can move a short distance in both directions along a common null vector. Conversely a feasible intersection of eight independent equalities is extreme.

**Exact enumeration.** I tested all 12,870 choices of eight active inequalities by integer elimination. There are 4,072 nonsingular systems, 3,080 feasible bases and 24 distinct solutions. I compared the full coordinate sets with the 16 deterministic assignments and the eight uniform-marginal boxes a⊕b=xy⊕αx⊕βy⊕γ. The canonical PR box has S²=16. The new Cargo test reconstructs the vertices with rational elimination and compares the two sets. Run it on the PR head and bind its result to this row. A test of 16+8=24 alone would also pass with the wrong vertices.

## OWE-4455 · The Cabello frame polytope

Worksheet input `DER-94`. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L88055) · [Finite list in Lean](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/lean4/PromptCabelloCensus.lean#L39) · [Basis replay](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/tfqm/derivations/evidence/results/FQ-CABELLO-FRAME-POLYTOPE-146/reviews/20261019_next_ten_audit/review_result.json#L9) · [Incidence input](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/lean4/DerivationDagQMClosure.lean#L226) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/recovered_sources/external_sources/anomalon/lean4/quantum_mechanics/DerivationDagQMClosure.lean)

Use nine context vertices and an edge for each ray joining its two contexts. A nonnegative frame function is a fractional perfect matching. Its positive support has independent incidence columns exactly when it is extreme. A support leaf forces weight one, so its component is a single edge. A remaining connected component has minimum degree two. Column independence implies edges ≤ vertices, hence it is a cycle. An even cycle allows an alternating perturbation. An odd cycle uniquely forces every edge to weight one half. Conversely each disjoint union of single edges and odd cycles covering all contexts has a unique positive solution and is extreme.

**Exact enumeration.** I inspected all 262,144 edge subsets of the source incidence graph. The component sizes and counts are 2+2+2+3 (24), 2+2+5 (36), 2+7 (36), 9 (48), and 3+3+3 (2). Thus 146 are extreme. Exactly 50 have no weight-one edge and 96 have one or more. An earlier independent basis replay gives 146 too. The archived theorem gives 2+72+72 as arithmetic without identifying the three predicates. To certify that partition, recover the predicates and compare their memberships with the enumerated supports. Reuse the existing finite list and formalize support independence for the real polytope.

## OWE-4684 · General k-cell projection bound

Worksheet input `TFQ-0609`. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L93780) · [Rust envelope](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/code/rust/src/tfqm_import/wdp/coda/k_cell_projection.rs#L20) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/rust_source_review_2026-11-12/pass2/slice_03_tfqm_wdp_g4.md)

On k≥2, g>0 and ν>0 put c=6k²g². Completing the square gives νt−ct²=ν²/(4c)−c(t−ν/(2c))². The maximum is at t*=ν/(12k²g²), and for 0≤t≤t* the expression is at least νt/2. Substitution k=2 gives c=24g². The Rust fixture k=3, g=1, ν=2, t=1/200 gives t*=1/54 and value 173/20000.

**Missing term.** To lower-bound an actual projection defect this needs a remainder estimate for the specified k-cell dynamics, for example Dₖ(t)≥νt−6k²g²t² on the declared interval. The evaluator accepts k and computes that polynomial. The k=2 owner establishes no uniform remainder at larger k. A closure proof must bound the relevant interaction sum for arbitrary k and exhibit the constants in that estimate.

## OWE-4703 · Four-tick history state

Worksheet input `DER-257`. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L94255) · [History and residual](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/code/rust/src/quantum_physics/src/regge_gravity_ghz_chern_finite_maps.rs#L458) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/rust_source_review_2026-11-12/pass2/slice_04_anom_quantum_physics_part_12.md)

Write Hₜ=Uᵗψ for t modulo four. For the lowering clock shift, the coefficient at t of (I⊗U−S₋⊗I)H is UHₜ−Hₜ₊₁=0, including the wraparound by U⁴=I. For the raising shift it is UHₜ−Hₜ₋₁=Uᵗ⁻¹(U²−I)ψ. Thus the raising residual is nonzero exactly when U²ψ≠ψ. In the source U=W diag(1,i)W†, ψ=(1,0), and the second entry of W†ψ has modulus 4/5. Each raising residual block has squared norm 64/25. With U=I both residuals vanish despite U⁴=I.

**Formal endpoint.** Reuse `build_page_wootters_audit` for the supplied fixture. State the universal lowering equality and the displayed iff separately. A universal positive raising-residual conclusion would be false.

## OWE-4711 · Marginals of integer masses

Worksheet input `TFQ-0690`. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L94455) · [Original marginal tests](https://github.com/dbccpage/anomalon/blob/cdbd787a9f011d6e3391db12a04d3c9e5436e8a5/omega_engine/crates_rs/omega_wdp/src/coda/q/finite_shadow_exact.rs#L816) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/rust_source_review_2026-11-12/pass2/slice_05_anom_wdp_p02.md)

For a joint array Jᵢⱼ=aᵢbⱼ, summing over j yields (Σb)aᵢ and summing over i yields (Σa)bⱼ. The pinned test actually obtains (2,3) and (5,0) from (2,3) and (1,0). Normalizing positive total masses recovers both probability marginals. For the second clause, a point mass on a pair projects to a point mass on each factor. It cannot project to (1,1). The source enumerates four positions and masses 1 through 4, giving all 16 of its fixtures.

**Correction.** The literal integer-vector equality fails without the unit-total condition on the opposite factor. Register the scaled identity and the support statement. The probability version also needs nonzero totals.

## OWE-4712 · Covering LP and fixed observation cost

Worksheet input `DER-340`. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L94480) · [Exact LP checker](https://github.com/dbccpage/anomalon/blob/cdbd787a9f011d6e3391db12a04d3c9e5436e8a5/omega_engine/crates_rs/omega_wdp/src/observation_cost.rs#L551) · [Fixed-cost owner](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/lean4/PricedObservation.lean#L463) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/rust_source_review_2026-11-12/pass2/slice_05_anom_wdp_p07.md)

Let Mᵤᵢ indicate that instrument i separates unresolved pair u. For x,y≥0 with Mx≥1 and Mᵀy≤c, one has Σy≤yᵀMx≤cᵀx. Equal values certify the covering LP optimum. To certify the minimum cost of a fixed instrument subset, also exhibit an integral feasible selection at that value or prove an integrality theorem for this matrix.

**Counterexample.** Three states have the same free label and three distinct protected answers. Give each state a unit-price test for “is this state i?”. Each test covers two of the three unresolved pairs. Putting 1/2 on every test and every pair gives matching primal and dual values of 3/2. Any single test leaves a pair unresolved, while two tests suffice. The integer optimum is 2. The historical checker’s return contract specifies the LP value. Reuse DER-340 for integral sufficiency and its fixed-cost fixtures.

## OWE-4823 · Phase kernel of the MUB Jacobian

The worksheet records no input. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L97255) · [Jacobian and phase test](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/code/rust/src/tfqm_import/mub/native/d6_exact_tangent_obstruction.rs#L361) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/rust_source_review_2026-11-12/slice_06_mub.md)

Each row comes from ωₑ(v)=|⟨e,v⟩|²−1/6. Its real derivative at v in the direction h is 2 Re(conj(⟨e,v⟩)⟨e,h⟩). For h=iv, this is the real part of a purely imaginary number, hence zero for all 18 rows. At nonzero v this gives a nonzero kernel vector in the 12 real coordinates, so rank≤11 and cokernel dimension 18−rank≥7.

**Formal endpoint.** The exact cyclotomic Rust implementation constructs the derivative, phase vector and rank. Its test uses the canonical triple and a nonzero unit vector. Bind those objects to the differential identity. A first-order impossibility claim for a particular target additionally needs that target outside the image. The dimension inequality alone cannot select one.

## OWE-4824 · Unbiased-vector exclusion on a box

The worksheet records no input. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L97280) · [Box checker](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/code/rust/src/tfqm_import/mub/native/mub6_interval_cover.rs#L28) · [Regional cover](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/code/rust/src/tfqm_import/mub/native/mub6_cover.rs#L176) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/rust_source_review_2026-11-12/slice_06_mub.md)

For a closed box Q, enclose each residual ωᵢ(Q), square the enclosing interval with lower endpoint zero whenever the interval crosses zero, and sum the lower endpoints. Then L(Q)≤Σωᵢ(v)² for every v∈Q. If L(Q)>0, a common unbiased vector in Q would force the sum to vanish. Even the six standard-basis terms suffice on some boxes. At the singleton zero vector these six contribute 1/6. For a box containing zero residual in each interval the certificate must abstain when the resulting lower bound is zero.

**Formal endpoint.** Use the exact interval enclosure owner. Show containment at every arithmetic operation and at each branch subdivision. A wider triple is covered only if all its entries lie inside the widened intervals in the fixed gauge. A global conclusion additionally requires a covering proof with no uncertified box.

## OWE-4833 · Retention and presentation signatures

Worksheet input `DER-69`. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L97505) · [Retention iff](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/lean4/WitnessedDifference/SignatureCensus.lean#L400) · [Functional iff](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/lean4/WitnessedDifference/SignatureCensus.lean#L532) · [Rust constructors](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/code/rust/src/category_theory/src/finite_functional_classification.rs#L170) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/rust_source_review_2026-11-12/slice_08_categories_hott_operads.md)

A native Lean owner already proves `retention_census` and `functional_census` as iff statements, with one matching finite witness per allowed signature. Of 64 retention flags, 19 are realizable (one singleton, four inactive nontrivial, fourteen active). Of 32 presentation flags, 20 are realizable. An injective presentation forces report factorization. A factored report inherits presentation stability. Violating either implication removes 12 distinct masks in total.

**Constructor check.** I independently transcribed the published constructors and recomputed each returned model’s signature on all allowed masks, recovering 19 and 20 exact matches. Retention minimality uses distinguishability by output histories under the transition. Reuse the two census theorems. To bind the original Rust API, run all 96 requests through the actual constructors, compare every flag and require the typed refusal on the other 57 masks.

## OWE-4834 · Self-reference signatures

Worksheet input `DER-68`. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L97530) · [Two-state constructor](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/code/rust/src/category_theory/src/finite_self_reference.rs#L442) · [Native bridge](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/lean4/WitnessedDifference/SelfReferenceBridges.lean#L129) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/rust_source_review_2026-11-12/slice_08_categories_hott_operads.md)

Use the flags total report, provenance supplied, provenance verified, stable report, comparison available and comparison successful, in that order. If any state lacks a report then all five other universal flags are false. With total reports there are three allowed (provided,verified) pairs, two stability choices and three allowed (available,success) pairs. This gives 1+3·2·3=19.

**Constructor check.** The two-state source takes reports (0,1) in the total case. The identity or swap context controls stability. A matching or mismatching observer controls provenance verification, and composing the later swap with the target controls comparison success. I recomputed each of the six per-model flags from the point checks for all 19 accepted masks. Reuse `SelfReferenceBridges` for the implications, then bind all 64 calls to the native constructor, including the 45 refusals.

## OWE-4835 · Dependent sections and mixed radices

The worksheet records no input. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L97555) · [Omega cardinality checker](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/code/rust/src/homotopy_type_theory/src/pi_type.rs#L88) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/rust_source_review_2026-11-12/slice_08_categories_hott_operads.md)

For ordered fibre sizes d₁,…,dₙ, appending digit a of radix d updates rank r to dr+a. For d>0 the inverse uses quotient and remainder, recovering both the preceding rank and a. Induction gives a bijection between sections and the positions below ∏dᵢ. An empty base has one section. A zero fibre makes the section space empty; reject any requested rank before division.

**Finite check.** I compared Cartesian enumeration with both rank directions for all 341 ordered profiles of lengths 0–4 and sizes 0–3, covering 1,555 sections. Compare digit significance with the original TFQM API before binding the ordered results. The current Omega `PiCardinalityWitness` only computes a checked product. Its left fold can report overflow for [u64::MAX,2,0] even though the section space is empty. Check for a zero fibre before bounded multiplication and retain a separate genuine-overflow case.

## OWE-4840 · Distribution-sensitive spectral floor

The worksheet records no input. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L97680) · [Historical theorem reference and verifier](https://github.com/dbccpage/anomalon/blob/cdbd787a9f011d6e3391db12a04d3c9e5436e8a5/omega_engine/crates_rs/omega_solvers/src/cert_phi1_distribution.rs#L43) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/rust_source_review_2026-11-12/slice_10_contracts_types_solvers.md)

Assume a symmetric Laplacian with L≥α(I−P), where P projects on constants, α>0, and vᵢ≥0. For positive mean μ let m₂=Σvᵢ²/Σvᵢ and t=αμ/(α+μ+m₂). Write a=α−t>0. Cauchy–Schwarz gives mean(v/(a+v))≥μ/(a+m₂)≥t/α. Hence F(t)=α·mean(1/(a+v))≤1. After conjugating diag(α+v−t)−αP by the inverse square root of its positive diagonal, positive semidefiniteness is exactly F(t)≤1. The supplied Laplacian inequality transfers this floor to L+diag(v).

**Sharp comparison.** F is strictly increasing below its first pole. Bisection must keep F(lo)≤1≤F(hi) and hi below that pole. With α=2 and loads (0,2), the coarse bound is 2/5, F(1/2)=20/21 and F(3/5)=120/119. The first root is 2−√2. With all loads zero use t=0 without dividing by Σv. Formalize the matrix comparison and provide a checked gap for any concrete graph. The archived verifier names a missing `PaperFOC004` source and accepts α as a premise.

## OWE-4845 · Demand accounting with cancellations

Worksheet input `DER-70`. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L97805) · [Four cancellation fixtures](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/code/rust/src/finite_probability/pfp_demand_accounting.rs#L178) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/rust_source_review_2026-11-12/slice_11_probability_state_numbers.md)

Put S=W∖D. Inclusion–exclusion gives |S∪B|−(|W|−|D|+|B|)=|D∖W|−|S∩B| with integer subtraction. Equality therefore holds exactly when the two errors have equal cardinality. On {0,1}, take W={0}, D={1}, B={0}. Both proposed conditions fail and both sides of the proposed count equal one. I also found all four such cancellations among the 64 two-element triples, matching the existing Rust control.

**Corrected count.** For one universe element there are five assignments obeying both conditions, seven obeying disjointness, and six obeying the subset condition. Independence per element gives 5ᵘ obeying both, 7ᵘ−5ᵘ violating only subset, and 6ᵘ−5ᵘ violating only disjointness. Reuse `classes` and register the corrected integer equivalence. Natural-number truncated subtraction has a different equality condition.

## OWE-4848 · Labelled bipartite graph counts

The worksheet records no input. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L97880) · [Labelled graph census](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/code/rust/src/finite_probability/pfp_refine_separates.rs#L317) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/rust_source_review_2026-11-12/slice_11_probability_state_numbers.md)

Build each simple undirected graph on labelled vertices by choosing a subset of the n(n−1)/2 possible edges. Accept a graph once if any assignment of one bit per vertex gives unequal bits at every edge. This is exactly bipartiteness, including disconnected graphs and isolated vertices. Counting witnesses instead of graphs would overcount the empty graph.

**Finite check.** Independent exhaustive enumeration for n=1,2,3,4,5 gives 1,2,7,41,376. Reuse the existing Rust test `pfp_refine_separates_labelled_bipartite_counts`. For a native proof of the census, identify bit masks with labelled edge sets and boolean proper colourings, then evaluate the five finite counts.

## OWE-6344 · Labelled C5 local-complementation orbit

The worksheet records no input. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L110280) · [Labelled C5 input](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/8050c66900899771766f33e8f5fdd200b7dd9120/workflows/tasks/certified_challenges/c024_local_clifford_graph_state_equivalence/judge_packet/cases/c024_poison_02_isomorphism_trap_c5.json) · [Move implementation](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/8050c66900899771766f33e8f5fdd200b7dd9120/workflows/tasks/certified_challenges/c024_local_clifford_graph_state_equivalence/reference_solver/graph.py#L71) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/legacy_2026-11-10/units/PFP-46.map.json#L61)

Starting from the labelled pentagon 01,12,23,34,04, apply local complementation at 2,4,3,1,0. I obtained exactly 02,24,14,13,03. Breadth-first closure under all five vertex moves reached 132 distinct labelled graphs. The target lies in this orbit. For any bipartition, complementing at a vertex on one side adds its cut row to certain other rows (or performs the corresponding column additions), preserving binary cut rank. Thus no cut can separate these two graphs.

**Formal endpoint.** Replay the sequence against the pinned C5 JSON with labels fixed. Certify the orbit count by reachability of every listed graph and closure under each move. Test a mutated endpoint against exact labelled equality.

## OWE-6345 · The two labelled P4 graphs

The worksheet records no input. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L110305) · [Labelled P4 inputs](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/8050c66900899771766f33e8f5fdd200b7dd9120/workflows/tasks/certified_challenges/c024_local_clifford_graph_state_equivalence/judge_packet/generate_cases.py#L212) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/legacy_2026-11-10/units/PFP-46.map.json#L43)

The source and target P4s are 01,12,23 and 02,12,13. On A={0,1} versus {2,3}, their cut matrices are [[0,0],[1,0]] and [[1,0],[1,1]]. Their ranks over F₂ are one and two. Local complementation preserves that rank, while swapping labels 1 and 2 is an ordinary graph isomorphism. Independent orbit enumeration reaches 11 labelled graphs and excludes the target.

**Formal endpoint.** Bind both labelled graphs to the example generated from `poison1`. Use the invariant to prove exclusion at any word length. Check the 11-element enumeration separately for the census clause.

## OWE-6346 · Local complementation is an involution

The worksheet records no input. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L110330) · [Local complementation](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/8050c66900899771766f33e8f5fdd200b7dd9120/workflows/tasks/certified_challenges/c024_local_clifford_graph_state_equivalence/reference_solver/graph.py#L71) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/legacy_2026-11-10/units/PFP-46.map.json#L8)

At v, toggle edge {i,j} exactly when i≠j, i,j≠v, and both are neighbours of v. Its own neighbour set is unchanged. Repeating the operation toggles each eligible edge twice, so it returns the original simple labelled graph. Induction gives sound replay of any finite word. Reversing the word gives the inverse. The certificate comparison must include every labelled edge and the vertex carrier.

**Finite check.** I checked all 256 graph/vertex inputs on four labels and all 5,120 on five labels. Port the toggle law on off-diagonal adjacency bits, then use induction for arbitrary words. The finite checks cover both archived examples.

## OWE-6357 · Pairwise tensor contraction

The worksheet records no input. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L110605) · [Contraction specification and implementation](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/8050c66900899771766f33e8f5fdd200b7dd9120/workflows/tasks/certified_challenges/c030_tensor_network_contraction_order/reference_solver/tensor_network.py) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/legacy_2026-11-10/units/PFP-47.map.json#L8)

For distinct named indices in each tensor and at most two tensors incident to each index, a dense pair contraction visits one scalar product for each assignment of the union I∪J. Its multiplicative work in the packet’s convention is ∏dim(I∪J). Summing over the shared indices leaves I△J, whose entry count is ∏dim(I△J). Each pair merge reduces the number of live tensors by one, hence n−1 merges complete a nonempty network. The total charge is the sum of these step costs.

**Boundary.** If index j is shared by three tensors then eliminating it at the first merge loses its value for the third tensor. The source rejects that input. A native model should require the same incidence bound, account for outer products, and distinguish the one scalar multiplication charge per assignment from separately counting additions.

## OWE-6358 · Optimal three-tensor contraction

The worksheet records no input. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L110630) · [DP test and size refusal](https://github.com/dbccpage/proposal_fidelity_protocol_pfp/blob/8050c66900899771766f33e8f5fdd200b7dd9120/workflows/tasks/certified_challenges/c030_tensor_network_contraction_order/tests/test_exact_dp_solver.py#L12) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/legacy_2026-11-10/units/PFP-47.map.json#L43)

With dimensions (2,64,64,2), first merging AB gives 8192 followed by 256, total 8448. First merging BC gives the same two costs. First merging the disjoint tensors AC materializes 2·64·64·2=16384 entries and the final step visits all 16384 assignments again, total 32768. These are all three first splits of three labelled leaves. Each order finishes with four output entries. Hence the minimum is 8448, attained twice, when outer products are allowed.

**Formal endpoint.** Bind the three costs and two optimal orders to the original network, then prove the subset-DP recurrence by splitting a contraction tree at its root. Preserve the independent size-bound control in the source test.
