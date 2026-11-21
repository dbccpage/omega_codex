# Agent 3 · Twenty derivation reviews

These 20 Agent 3 worksheet rows are provisional Grade 3 candidates. The assignment at `c17f0f2fc` leaves its grade cells blank. I selected rows by the repository’s roughly twelve-hour rubric for proof, replay and registration, excluding the published Grade 1 worksheets and the reviewed Grade 2 packets. PR #488 identified twelve Grade 1 rows that overlapped the initial selection. Their results are available there. This revised review counts twenty distinct candidates outside that overlap. [Assignment](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/effort_review_4x550/agent-3.tsv) · [Grading rubric](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/effort_review_4x550/README.md) · [Grade 1 results](https://github.com/dbccpage/omega_codex/blob/ccf391cab1c1a78ffbb012c8602d50f2fa02d41b/dag/derivations/integration/agent3_grade_one_final/RESULTS.md)

Each entry links to the worksheet’s original DAG statement and its source. The input IDs come from the worksheet. Source links for entries without a recorded input identify evidence for a possible dependency. All outcomes below are review results or proposed proofs. None has been newly registered as a DAG discharge in this change.

I independently enumerated the no-signalling vertices, Cabello supports, finite observer signatures and primitive binary orbits. I also recounted the S3 theorem dependencies and mutation records and recomputed the tagged 35/142 totals. The Rust regression for OWE-4451 can be run from the repository root with `cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g05 --test test_grade3_no_signalling_vertices`. The cloud checkout failed during setup. A native run of the new test is outstanding.

## OWE-4251 · S3 Rust and Lean comparison corpus

Worksheet input `DER-342`. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L82954) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/omega_products_2026-11-13/s3/README.md) · [Run receipt](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/omega_products_2026-11-13/s3/results.json) · [Corpus specification](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/omega_products_2026-11-13/s3/coverage.json)

The 2,048 C5 cases factor as 16 offer subsets × 64 price triples × two hidden values. The pinned gate records 4,848 requests in total, zero false accepts and zero valid inputs rejected. Its clean-build record also gives 4,848 responses and the same LF-normalized response hash, `ed3f17e7b30528d34b0ff88639a86a3122fab0e5d5a5f95459656ae62b83fa93`. The C5 cases are a subset of the total.

**Completion path.** Reuse the original Rust comparison driver and Lean JSON executable. Reconstruct the request stream in its declared order, require a one-to-one response for every request, check verdicts and decoded receipts, then check the response hash. A driver that skips the opt-in Lean test must fail this gate. The archived execution is evidence for commit `6f61f9c84117dae29270bc352ad2e9f94b573e70`. Verify the recorded source hashes against the candidate native owner before reusing that run.

## OWE-4252 · Theorem dependencies and ten semantic mutations

Worksheet input `DER-342`. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L82979) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/omega_products_2026-11-13/s3/RESULTS.md) · [Theorem-by-theorem receipt](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/omega_products_2026-11-13/s3/lean_receipt.json) · [Mutation results](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/omega_products_2026-11-13/s3/results.json)

I grouped the 49 named declarations in the source receipt by their actual axiom sets. Twelve have no axioms, 18 use only `propext`, and 19 use both `propext` and `Quot.sound`. The mutation log contains ten distinct mutated-source hashes. All ten name a theorem in that inventory and report rejection at the target theorem. The JSON transport is listed separately and uses `Classical.choice`.

**Completion path.** Pin the source and toolchain, enumerate the authored declarations independently, and compare names as well as buckets. Kernel-check the baseline first. Run each mutated definition against its named theorem, require the expected failure there, then restore the source and require success. A syntax failure elsewhere cannot demonstrate sensitivity to that semantic change.

## OWE-4268 · Absolute convergence of the survivor product

Worksheet input `DER-51`. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L83379) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/recovered_sources/2026-11-06-original-mss-tower/omega_uros_mssn_complete_math.md#L1118)

Let A(T) count primitive generators g with 0<a(g)≤T. Require finite A(T) for finite T and set σ₀=limsup_{T→∞} log(max(1,A(T)))/T. For x=Re(s)>σ₀ choose c with σ₀<c<x. Eventually A(n+1)≤exp(c(n+1)), so the contribution of the shell n≤a(g)<n+1 to Σ exp(−x a(g)) is at most exp(c)·exp(−(x−c)n). The geometric series converges. For the infinite tail, |exp(−s a(g))|≤1/2, and the absolute log series of each factor is bounded by twice that modulus. This proves absolute product convergence. If the first-power series converges for real x≥0, then A(T)≤exp(xT)Σexp(−x a(g)), giving the converse growth bound for an infinite primitive set.

**Completion path.** Formalize the finite sublevel sets, shell comparison and absolutely summable logarithms. Separate the empty and finite generator cases and leave the equality line open. Infinitely many generators all at cost one violate local finiteness and invalidate the shell argument.

## OWE-4270 · When the survivor product becomes the classical Euler product

Worksheet input `DER-51`. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L83429) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/recovered_sources/2026-11-06-tower-zeta/00_general_theory_uros_mssn_math.md#L1132)

Apply the convergence proof of OWE-4268 to the primitive count in this source. For a factor-by-factor identification with the Riemann Euler product, the primitive norms must enumerate every rational prime exactly once, with cost log p. Then exp(−s log p)=p⁻ˢ, and unique prime factorization identifies finite multisets with positive integers on Re(s)>1. The map must preserve multiplicities as well as costs. Sending two generators to 2 doubles its Euler factor, while omitting 3 removes its factor.

**Completion path.** Parameterize the theorem by the prime bijection and additive extension, and transport the absolutely convergent series through unique factorization. To apply it to a particular tower one must construct that bijection. The analytic continuation or zero distribution of the classical zeta function requires additional results.

## OWE-4275 · Infinite naming pressure

Worksheet input `DER-51`. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L83554) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/recovered_sources/2026-11-06-tower-zeta/mssn_infinity_and_riemann_shadow.md#L238)

For finite Wₙ and finite nonnegative integer increments define Bₙ=Σ_{w∈Wₙ}Δ(w). If S(n+1)=S(n)+Bₙ and S(0) is finite, induction on N gives S(N)=S(0)+Σ_{n<N}Bₙ. Taking the supremum of the finite partial sums gives the extended-natural series. Infinitely many positive Bₙ force unbounded partial sums since the kth positive stage adds at least one. Finitely many positive Bₙ yield an eventually constant finite sum.

**Missing condition for the stated iff.** Relate nonempty Wₙ to Bₙ>0 using the witness’s validated positive minimal increment. If every Wₙ is a singleton and every Δ is zero, all stages are nonempty but S stays constant. Use finite multisets or disjoint births and prove the step recurrence before reading the supremum as the number of surviving names.

## OWE-4276 · The two-state leakage determinant

Worksheet input `DER-51`. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L83579) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/recovered_sources/2026-11-06-tower-zeta/mssn_infinity_and_riemann_shadow.md#L2242)

For T=[[1,ε],[0,1+ε]] the off-diagonal entry of I−uT is −εu and its lower-left entry is zero. The determinant is (1−u)(1−(1+ε)u). For ε>0 the roots are distinct and positive. Substitution u=exp(−(s−σ)) gives real parts σ and σ+log(1+ε) for real σ, regardless of the logarithm branch. At ε=1 the polynomial is 1−3u+2u² with roots 1 and 1/2. At ε=0 the shift disappears.

**Completion path.** Prove the polynomial identity over a commutative ring and the root-location corollary over the complex numbers with ε>0. The determinant has zeros there and its reciprocal has poles. To infer leakage from an engine, supply the particular growing diagonal entry 1+ε.

## OWE-4277 · Triangular transfer and off-line roots

Worksheet input `DER-51`. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L83604) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/recovered_sources/2026-11-06-tower-zeta/mssn_infinity_and_riemann_shadow.md#L2445)

Order the finite states topologically when the directed off-diagonal support is acyclic. After a simultaneous permutation of rows and columns, the determinant of I−uT is the product of the diagonal factors 1−λᵢu. A nonzero λᵢ contributes the root 1/λᵢ with its multiplicity. On the source’s positive diagonal, taking absolute values in the exponential substitution gives Re(s)=σ+log λᵢ.

**Counterexample to the stronger inference.** The three-state matrix with diagonal (1,1,1), T₁₂=T₂₃=1 and other off-diagonal entries zero is persistent, nonnegative and has acyclic positive leakage. For this matrix det(T)=1 and det(I−uT)=(1−u)³. Strict leakage does not force a diagonal entry above one. A theorem producing an off-line root needs an amplification hypothesis or a derivation of it. Prove the result using the number of transfer states m; the number of bracket states need not equal the arity k.

## OWE-4278 · Expansion over free survivor multisets

Worksheet input `DER-51`. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L83629) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/recovered_sources/2026-11-06-tower-zeta/mssn_infinity_and_riemann_shadow.md#L329)

For a finite generator set F, multiply the geometric series of the individual factors. A term chooses one multiplicity per generator; its coefficient is exp(−sΣ m(g)a(g)). For an increasing exhaustion of a countable generator set, every finite-support multiset eventually appears. At x=Re(s)>σ₀ the positive majorant is the convergent product from OWE-4268, permitting passage to the limit and rearrangement. This proves the claimed sum over the free commutative monoid, with one term for the empty multiset.

**Completion path.** Supply the equivalence between tower survivors and finite-support multiplicities, and prove cost additivity under it. If a later stage identifies two generators of equal positive cost, the free expansion counts two degree-one terms while the quotient has one. This isolates exactly where quotient compatibility is used.

## OWE-4280 · Full binary shift and primitive orbit counts

Worksheet input `DER-51`. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L83679) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/recovered_sources/2026-11-06-tower-zeta/rh-local/03_mssn_and_arithmetic.md#L37) · [Transfer and orbit formulas](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/education/9_omega_engine_documentation/004_oepfp/math/08_math_transfer_operators_periodic_orbits_and_zeta.md)

The all-ones matrix has eigenvalues 2 and 0, so det(I−zA)=1−2z. There are 2ⁿ labelled binary words fixed by the nth shift. Partition them by least period to get 2ⁿ=Σ_{d|n}d·P(d), with P(d) the number of primitive cyclic orbits. For prime n only the two constant words have smaller period, giving P(n)=(2ⁿ−2)/n. Independently grouping words by cyclic rotation gave P(1)…P(8)=2,1,2,3,6,9,18,30.

**Product identity.** Taking formal logarithms, the coefficient of zⁿ in log ∏(1−zᵈ)⁻ᴾ⁽ᵈ⁾ is (1/n)Σ_{d|n}d P(d)=2ⁿ/n. These are the coefficients of −log(1−2z). Formalize the finite orbit count first, then prove the series equality coefficient by coefficient. The same expansion converges analytically for |z|<1/2.

## OWE-4411 · Historical floating-point debt and the diagnostic gate

Worksheet input `DER-263`. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L86955) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/recovered_sources/external_sources/anomalon/lean4/quantum_mechanics/DerivationDagQMClosure.lean) · [Lean theorem](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/lean4/DerivationDagQMClosure.lean#L1147) · [Scoped float-policy inventory](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/tfqm/derivations/implementation/evidence/pages/nodes/FQ-IMPL-F64-GATING.md)

The seven source numbers add to 79. The Lean theorem’s third conjunct proves that sum, a Boolean refusal example and the equality test on a five-bit mask. It does not enumerate tracked files. Another preserved FQ inventory reports 370 legacy-debt files and an empty sealed map for its own scope. These counts require explicit revision and population identifiers.

**Completion path.** Recover the seven-crate manifest at the claimed revision, deduplicate paths and count each crate’s actual entries, with a separate check that its sealed table is empty. Then submit a diagnostic float proposal through the real authorization entry point, with all five packet fields present, and require refusal for lack of exact evidence. Use an exact positive control on the same packet. The policy text, historical total and operational refusal are three different evidence items.

## OWE-4422 · Historical DAG and 25-family drop-one check

Worksheet input `DER-263`. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L87230) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/recovered_sources/external_sources/anomalon/lean4/quantum_mechanics/DerivationDagQMClosure.lean) · [Drop-one theorem](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/lean4/DerivationDagQMClosure.lean#L1327) · [Historical Rust count arrays](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/code/rust/src/tfqm_import/dag_witnesses.rs#L1348)

The native declaration gives status buckets 132+0+25+14+3+3=177, ten stage counts 14+11+2+6+9+35+30+19+44+7=177, and route counts 149+12+11=172. Its 25-family theorem constructs the mask f(j)=(j≠k) for each k. This proves exactly one bit is false. Two categories could trade a node and still give the same total. The 35- and 142-row Rust lists contain 177 distinct node names across both lists, giving an independent membership set to start from.

**Completion path.** Join the historical node and route manifests by ID, check unique membership, categorical counts and endpoint existence, then match the 25 flags to named families. Omit one actual family at a time and replay its affected composition or record the missing obligation. The present Omega DAG has its own population; scope these counts to the historical graph.

## OWE-4434 · C4 holonomy and the 35/142 prompt tallies

Worksheet input `DER-263`. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L87530) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/recovered_sources/external_sources/anomalon/lean4/quantum_mechanics/DerivationDagQMClosure.lean) · [Universal cochain identity](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/lean4/DerivationDagQMClosure.lean#L1919) · [35 labelled pairs](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/code/rust/src/tfqm_import/dag_witnesses.rs#L1872) · [142 source rows](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/code/rust/src/tfqm_import/dag_witnesses.rs#L1935)

Summing the four directed edge increments gives 5[(3−2+4−5)i+(7−4+3−2)]=20 for every integer i. The reconstructed potential telescopes to zero, so the missing-edge discrepancy is also 20. From the Rust source I read 35 labelled (shadow,countermodel) pairs with sums 2540 and 921. For the next 142 rows I recomputed shadow=4i+3r+d and countermodel=i+2r from the listed stage r, route count d and index i=36,…,177. The sums are 63620 and 16885. All 177 labels are distinct. Combined totals are 66160 and 17806.

**Completion path.** Reuse the universal Lean identity for the cycle. Bind the row-by-row source replay to the original prompt manifest and compare each labelled value. Swapping two shadow entries preserves their sum and should fail the labelled comparison. A claim about the scientific validity of every individual prompt would require evidence beyond these integer tallies.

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

## OWE-4840 · Distribution-sensitive spectral floor

The worksheet records no input. [DAG statement](https://github.com/dbccpage/omega_codex/blob/2dde08f2fc4ff1ddf02a123af4591cc4730a64c4/dag/derivation_dag.json#L97680) · [Historical theorem reference and verifier](https://github.com/dbccpage/anomalon/blob/cdbd787a9f011d6e3391db12a04d3c9e5436e8a5/omega_engine/crates_rs/omega_solvers/src/cert_phi1_distribution.rs#L43) · [Intake source](https://github.com/dbccpage/omega_codex/blob/c17f0f2fca39b23b96fd6647fec975adc5dc2e7d/dag/derivations/integration/rust_source_review_2026-11-12/slice_10_contracts_types_solvers.md)

Assume a symmetric Laplacian with L≥α(I−P), where P projects on constants, α>0, and vᵢ≥0. For positive mean μ let m₂=Σvᵢ²/Σvᵢ and t=αμ/(α+μ+m₂). Write a=α−t>0. Cauchy–Schwarz gives mean(v/(a+v))≥μ/(a+m₂)≥t/α. For r<minᵢ(α+vᵢ) define F(r)=α·mean(1/(α+v−r)). Then F(t)=(α/a)(1−mean(v/(a+v)))≤(α/a)(1−t/α)=1. After conjugating diag(α+v−t)−αP by the inverse square root of its positive diagonal, positive semidefiniteness is exactly F(t)≤1. The supplied Laplacian inequality transfers this floor to L+diag(v).

**Sharp comparison.** F is strictly increasing below its first pole. Bisection must keep F(lo)≤1≤F(hi) and hi below that pole. With α=2 and loads (0,2), the coarse bound is 2/5, F(1/2)=20/21 and F(3/5)=120/119. The first root is 2−√2. With all loads zero use t=0 without dividing by Σv. Formalize the matrix comparison and provide a checked gap for any concrete graph. The archived verifier names a missing `PaperFOC004` source and accepts α as a premise.
