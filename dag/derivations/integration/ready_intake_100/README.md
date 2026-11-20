# One hundred derivations from the ready queue

Starting after OWE-3094, the first 117 rows yield 100 results and 17 passes. The last row examined was OWE-3237. Resume at **OWE-3238**. Counts follow target IDs, so two targets requesting the same theorem remain two queue entries.

Four obligations are formally discharged by new native Lean owners. The other 96 results below have written derivations, with finite replays or existing formal declarations where cited. Their original native proof obligations remain open. The 17 passed-over entries give the counterexample, missing terms or unverified evidence. [Results, queue inputs and source digests](results.json) · [Verification commands and outcomes](checks.md)

**Passed over** OWE-3101, OWE-3105, OWE-3108, OWE-3110, OWE-3115, OWE-3116, OWE-3120, OWE-3121, OWE-3145, OWE-3147, OWE-3151, OWE-3159, OWE-3160, OWE-3171, OWE-3183, OWE-3185, OWE-3193.

## OWE-3095 · Clock error on an interval

Set eᵢ = κ(rᵢ₊₁−rᵢ)−dᵢ. Summing from s to t−1 cancels every internal reading and leaves precisely the signed interval discrepancy. Its absolute value is at most Σ|eᵢ| ≤ Σβᵢ, including the empty interval. Apply this identity on each block. Retaining its endpoints and total duration preserves its signed error exactly. A refined block with total fine budget at most its old budget therefore meets the old bound on every interval of retained endpoints.

[finite_chain_clock.rs](../../../../code/rust/src/tfqm_import/engine/engine_measurement/src/finite_chain_clock.rs)

## OWE-3096 · Adjacent Majorana braids

Write A=γₐ₊₁γₐ. The Clifford relations give A*=−A, A²=−I and [A,P]=0. Thus U*U=I, U²=iA and U⁴=I. For adjacent bilinears A,B one has AB=−BA and (1+A)(1+B)(1+A)=2(A+B), symmetric in A,B. The two-factor products differ by 2AB before multiplication by their common scalar. Disjoint bilinears commute by four interchanges.

[majorana_parity_algebra.rs](../../../../code/rust/tests/tfqm_majorana/majorana_parity_algebra.rs) · [majorana_fock_algebra.rs](../../../../code/rust/src/tfqm_import/engine/engine_majorana/src/majorana_fock_algebra.rs)

## OWE-3097 · Signed permutations of generators

Conjugate each generator by (1+A)/√2. A generator commuting with A stays fixed. For γⱼ and γⱼ₊₁ the conjugates are Aγⱼ=γⱼ₊₁ and Aγⱼ₊₁=−γⱼ. Inverting reverses the signed swap. Both adjacent three-letter products send the ordered triple to (γⱼ₊₂,−γⱼ₊₁,γⱼ), while disjoint swaps commute. This computes the Fock action on every generator for each requested size.

[ready_followup.rs](../../../../code/rust/tfqm/tests/ready_followup.rs) · [braid_action.rs](../../../../code/rust/src/tfqm_import/engine/engine_majorana/src/braid_action.rs)

## OWE-3098 · Two-mode even-sector braids

In the ordered even occupation basis (empty, doubly occupied), the two outer bilinears are diag(−i,i) and the middle one is −iX in the convention of the test. Multiplication by (1+i)/2 after adding I gives respectively R, FRF and R. Restrict the three-factor identity of OWE-3096 to this common invariant subspace to get R(FRF)R=(FRF)R(FRF).

[majorana_parity_algebra.rs](../../../../code/rust/tests/tfqm_majorana/majorana_parity_algebra.rs)

## OWE-3099 · Finite braid images

Start with I and repeatedly multiply each newly discovered matrix by each generator, comparing all entries exactly over ℚ(i). Every visited matrix is a word. Closure contains every word by induction, and U⁻¹=U³ supplies inverses. The replay closes at 96 even-sector matrices and 768 full matrices. Filtering the former for zero off-diagonal and equal diagonal entries leaves four scalars.

[majorana_parity_algebra.rs](../../../../code/rust/tests/tfqm_majorana/majorana_parity_algebra.rs)

## OWE-3100 · Ising fusion paths

The unit fixes each label, ψ²=1, ψσ=σ and σ²=1+ψ. The multiplication matrices obey these same relations, proving associativity by bilinearity. Multiplication by σ takes (a,b,c) to (b,a+c,b), giving the two asserted powers by induction from σ. Each parity sector has 2ⁿ⁻¹ basis states by toggling one occupation bit. The exact table test iterates every pair and triple and rejects the unit, exchange and associativity mutants individually.

[majorana_parity_algebra.rs](../../../../code/rust/tests/tfqm_majorana/majorana_parity_algebra.rs)

## OWE-3101 · Passed over · Missing nonzero coupling

At the permitted t=Δ=μ=0 the Hamiltonian vanishes and every γ commutes with it. For t=Δ≠0 the disjoint bond expression leaves exactly the two ends unpaired. The finite nonzero sweet-spot test passes, but the unrestricted exclusivity clause has this counterexample.

[majorana_parity_algebra.rs](../../../../code/rust/tests/tfqm_majorana/majorana_parity_algebra.rs)

## OWE-3102 · Kitaev spectrum and detuning

At unit coupling the L−1 disjoint bond involutions commute. Each joint sign pattern has multiplicity two by expanding its spectral projector in Clifford monomials and tracing. The unused boundary Majorana pairs opposite parities. Summing the signs gives the listed spectra. At L=2 the detuned odd block of H+I has diagonal (1,1) and off-diagonal of modulus 1. The even block has diagonal 1±1/2 and off-diagonal of modulus 1, giving determinant −1/4. The on-site bilinear containing γ₁ gives a nonzero commutator.

[majorana_parity_algebra.rs](../../../../code/rust/tests/tfqm_majorana/majorana_parity_algebra.rs)

## OWE-3103 · Boundary Pfaffians

Encode each real bilinear coefficient by opposite entries in A. The open chain leaves two zero rows. Adding the end bond gives a unique perfect matching of the six modes and hence a single nonzero Pfaffian monomial. Reversing just that bond negates it. The skew determinant is the square of the Pfaffian for all three matrices. Every iγⱼγₖ is self-adjoint and even, so every real linear combination preserves parity.

[majorana_parity_algebra.rs](../../../../code/rust/tests/tfqm_majorana/majorana_parity_algebra.rs) · [majorana_fock_algebra.rs](../../../../code/rust/src/tfqm_import/engine/engine_majorana/src/majorana_fock_algebra.rs)

## OWE-3104 · Retraction of a tetron chain

There are 4T internal bonds and 2(T−1) links. On the specified carrier the graph has T+1 components, so E−V+c=(6T−2)−6T+(T+1)=T−1. Each of the T−1 faces closes a cycle with its own inter-tetron link. These boundaries are independent and exhaust the cycle space. Each boundary has even incidence at every vertex, yielding d₁d₀=0. Rank-nullity now gives H¹=0.

[majorana_parity_algebra.rs](../../../../code/rust/tests/tfqm_majorana/majorana_parity_algebra.rs)

## OWE-3105 · Passed over · Dimension factor in the stated trace condition

For k<p−1, (DX−XD)xᵏ=((k+1)−k)xᵏ. At k=p−1 the first term vanishes and −(p−1)=1 in the field. Differentiation is well defined since D(xᵖ)=0. Thus the commutator is I and its trace is p·1=0. In general the trace obstruction is n c≠0 in the coefficient field for a proposed scalar commutator on n coordinates. In particular the proposed alternative that c alone be nonzero modulo p fails in this very example with c=1. OWE-3114 and OWE-3158 give the valid versions.

[heisenberg.rs](../../../../code/rust/src/engine_lie_theory/src/heisenberg.rs)

## OWE-3106 · Orders of two symplectic groups

Counting ordered symplectic bases gives 3·2 in dimension two. In dimension four the first nonzero vector has 15 choices, its partner has 8, and their symplectic complement supplies 6 bases. An automorphism is determined by its basis images. Exact breadth-first closure from the declared generators checks MᵀJM=J for each matrix and reaches both upper bounds, 6 and 720.

[pauli_symplectic.rs](../../../../code/rust/src/engine_lie_theory/src/pauli_symplectic.rs)

## OWE-3107 · Fibres of the one-qubit Clifford action

On Pauli labels H interchanges X,Z and S fixes Z and sends X to XZ modulo phase. These generate all six permutations of the three nonzero labels. Starting at the identity and multiplying exact cyclotomic matrices by H and S closes at 192 distinct elements. Each fibre is a coset of the kernel and has 192/6=32 elements.

[clifford_regression.rs](../../../../code/rust/src/engine_lie_theory/tests/clifford_regression.rs) · [pauli_symplectic.rs](../../../../code/rust/src/engine_lie_theory/src/pauli_symplectic.rs)

## OWE-3108 · Passed over · Quaternion normalization

At q=2, N(q)=4 and U=2I. The specified Pauli trace gives 4δⱼₖ whereas scalar quaternion conjugation induces the identity rotation. The trace formula requires division by N(q).

[su2.rs](../../../../code/rust/src/engine_lie_theory/src/su2.rs) · [su2_matrix.rs](../../../../code/rust/src/engine_lie_theory/src/su2_matrix.rs)

## OWE-3109 · Rational spin lifts

Conjugating pure quaternions determines the conjugator up to a central rational scalar. Such a representative scales to norm one exactly when its norm is a rational square, with two choices of sign. Quaternion norm is multiplicative. Among the orientation-preserving signed coordinate permutations, diagonal sign changes and cyclic permutations have unit lifts (coordinate units and (1±i±j±k)/2). They form the order-12 even subgroup. A quarter turn has representative 1+k of norm 2, so its other coset has class 2. The example 2+i has norm 5.

[su2.rs](../../../../code/rust/src/engine_lie_theory/src/su2.rs)

## OWE-3110 · Passed over · Rotation traces

The identity plane rotation has finite order and trace 2, outside the proposed five values. Those values describe possible rational cosines. In SO(2,ℚ) both cosine and sine must be rational, also excluding primitive third and sixth roots.

[finite_order.rs](../../../../code/rust/src/engine_lie_theory/src/finite_order.rs)

## OWE-3111 · Peres–Mermin signs

Take rows (XI,IX,XX), (IZ,ZI,ZZ), (XZ,ZX,YY), with juxtaposition denoting tensor product. Within each row or column the operators commute. Using XZ=−iY and ZX=iY gives three positive row products and column signs +,+,−. Multiplying all scalar row equations and then all column equations would count every assigned value exactly once on either side but give opposite products.

[test_mermin_peres_observer.py](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/127b1519ded2786543d727ecb666dcdf079c1795/code/python/src/majorana/test_mermin_peres_observer.py)

## OWE-3112 · Braid word and Fock action

The scalar (1+i)/2 equals exp(iπ/4)/√2. Applying the Clifford calculation of OWE-3096 and OWE-3097 gives the two signed conjugates, inverse action and adjacent and distant relations. The exact two-mode word closure in OWE-3099 gives 768, including phases. Together these apply to all generators present at one through three sites.

[ready_followup.rs](../../../../code/rust/tfqm/tests/ready_followup.rs) · [majorana_parity_algebra.rs](../../../../code/rust/tests/tfqm_majorana/majorana_parity_algebra.rs) · [majorana_fock_algebra.rs](../../../../code/rust/src/tfqm_import/engine/engine_majorana/src/majorana_fock_algebra.rs)

## OWE-3113 · Sparse and Fock Kitaev generators

For distinct a,b, [iγₐγᵦ,γₖ]=2i(δᵦₖγₐ−δₐₖγᵦ). Linearity therefore computes the dense commutator from the sparse coefficient list at any rational parameter choice, including the three controls. At unit sweet-spot coupling only the disjoint interior pairs occur. Their signs and the free end occupation give multiplicities (2,2) and (2,4,2), with one ground state of each parity as in OWE-3102.

[ready_followup.rs](../../../../code/rust/tfqm/tests/ready_followup.rs) · [majorana_parity_algebra.rs](../../../../code/rust/tests/tfqm_majorana/majorana_parity_algebra.rs) · [majorana_fock_algebra.rs](../../../../code/rust/src/tfqm_import/engine/engine_majorana/src/majorana_fock_algebra.rs) · [sparse_kitaev.rs](../../../../code/rust/src/tfqm_import/engine/engine_majorana/src/sparse_kitaev.rs)

## OWE-3114 · Positive-characteristic CCR

Order the monomial basis by degree. DX has diagonal (1,2,…,p−1,0) and XD has diagonal (0,1,…,p−1). Their difference is all ones modulo p, including the last entry. Off-diagonal entries vanish. The identity thus has zero trace in this representation.

[heisenberg.rs](../../../../code/rust/src/engine_lie_theory/src/heisenberg.rs)

## OWE-3115 · Passed over · Unnormalized cochains

For the allowed constant function f=1 one has δf(1,1)=1. The non-coboundary conclusion can be proved: equality to the normalized cocycle at (0,0) would first force f(0)=0. The asserted intermediate identity for all four functions is false.

[test_phase_fiber_cocycle.py](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/127b1519ded2786543d727ecb666dcdf079c1795/code/python/src/majorana/test_phase_fiber_cocycle.py) · [fsp-bf-2group-sign-claim.md](../../tfqm/derivations/independent/fsp-bf-2group-sign-claim.md)

## OWE-3116 · Passed over · Transducer descent criterion

Descent to Q requires agreement for all words with the same q, including words ending in different transducer states. For example let memory track length parity over a unary alphabet and let a sequential transducer emit one letter per completed pair and track the length modulo four. Lengths 0 and 2 have the same q and opposite output parity; the terminal transducer state already determines that parity. Testing agreement only within each joint (q,t) misses this collision. The construction class and the treatment of terminal outputs need to be specified for the stated criterion.

[finite_history_context.rs](../../../../code/rust/src/engine_category_theory/src/finite_history_context.rs)

## OWE-3117 · Scope of guarded-history coherence

The Lean file proves that legal helper moves preserve runs and that local face moves preserve closed-cochain values. To deduce equality for arbitrary parallel paths requires a chain of such moves between the paths. The module header expressly assigns that simple-connectivity step to the written proof. This is an audit of the formal scope, not a disproof of the global paper theorem.

[GuardedHistoryCoherence.lean](../../../../lean4/WitnessedDifference/GuardedHistoryCoherence.lean) · [genesis_guarded_history.rs](../../../../code/rust/src/tfqm_import/wdp/genesis_guarded_history.rs)

## OWE-3118 · Simplex boundary cancellation

Put ψ(ij)=xᵢ∧xⱼ/2. Then ψ(jk)−ψ(ik)+ψ(ij)=(xⱼ−xᵢ)∧(xₖ−xᵢ)/2. In the alternating boundary of a tetrahedron every edge occurs twice with opposite signs. One dimension higher each triangle likewise occurs twice, with the same weight on both occurrences. Both sums vanish over ℚ, and applying the 3D bivector-to-vector identification preserves the first identity.

[simplicial_dynamics.rs](../../../../code/rust/src/tfqm_import/engine/engine_general_relativity/src/simplicial_dynamics.rs)

## OWE-3119 · Counting surface group representations

In an irreducible representation of dimension d, averaging conjugates gives Σₐρ(aba⁻¹)=|G|χ(b)I/d. Character orthogonality then gives Σₐ,ᵦρ([a,b])=|G|²I/d². In the regular representation the identity coefficient is trace divided by |G|, and each irreducible occurs d times. Raising the central commutator sum to power g gives the stated formula. At g=1 the class counts 5,3,17 give 40,18,18360. At g=2 use degrees (1,1,1,1,2), (1,1,2), and (1,2,2,3,3,4,4,5,6) to obtain 2176,486,3309120.

[tfq_1051_fgauge_mednykh_2d_yang_mills.md](../../tfqm/derivations/14_finite_gauge/tfq_1051_fgauge_mednykh_2d_yang_mills.md) · [fqcd_strong_coupling_area_law_test.rs](../../../../code/rust/tfqm/tests/fqcd_strong_coupling_area_law_test.rs)

## OWE-3120 · Passed over · One-sided inverse in dressing

In End of a countably infinite vector space, let g be the left shift and its right inverse the right shift. Their reverse product kills the first basis vector. Put these maps at the middle vertex, identities at both ends, and set A₀₁=A₁₂=I and A₀₂=0. The dressed curvature is the reverse product at the middle, while dressing K gives I. Two-sided inverses suffice.

[dressing_field_proofs.md](../../tfqm/derivations/24_dressing_field/sources/dressing_field_proofs.md) · [hierarchical_nonabelian_dfm_finite_map.md](../../tfqm/derivations/24_dressing_field/hierarchical_nonabelian_dfm_finite_map.md)

## OWE-3121 · Passed over · Canonical key scope

The concrete classification in TFQ-0459 assumes well-formed duplicate-free collections and minimizes over datum and form relabelings. Sorting labels alone leaves, for example, a mark on the first versus second of two interchangeable data with different keys. The source supplies a conditional theorem for an abstract orbit representative and a bounded criterion for the byte serialization. The unrestricted every-state wording lacks the required terms.

[tfq_0459_canonical_key_classification.md](../../02_genesis/tfq_0459_canonical_key_classification.md) · [genesis_proofs.md](../../02_genesis/genesis_proofs.md)

## OWE-3123 · Quadratic Gauss sums

Translation by t multiplies a linear character sum by ψ(ct); choose t with ψ(ct)≠1 to get zero. Complete the square in G and discard the unit phase. In its absolute square the invertible change (x,y)↦(x−y,x+y) gives Σᵤ,ᵥψ(auv)=q. For a prime, write g=Σχ(t)ζᵗ using the quadratic character. Complex conjugation gives ḡ=χ(−1)g, hence g²=χ(−1)p. Between distinct chirp slopes the normalized inner product has modulus √q/q; at one slope ordinary character orthogonality gives an orthonormal basis.

[character_sums.rs](../../../../code/rust/src/engine_number_theory/src/character_sums.rs)

## OWE-3126 · Legality reports at every depth

From a reserve n, k successive removals are legal exactly when k≤n. If m<n, m+1 removals distinguish them. Thus a report deciding all depths is injective. Reserves r and r+1 clip to the same positive depth r, but after a removal clip differently. Every finite reserve refuses a sufficiently long removal word; its clipped profile differs from the saturated profile at depth n+1.

[NativeHistoryGuard.lean](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/127b1519ded2786543d727ecb666dcdf079c1795/lean4/NativeHistoryGuard.lean)

## OWE-3128 · Five commuting Pauli triples

Three triples are (XI,IX,XX), (YI,IY,YY), (ZI,IZ,ZZ). The other two are (XY,YZ,ZX) and (XZ,YX,ZY). Ignoring phases, the sum of the first two labels in each triple is its third. Distinct labels commute within each triple since they differ on an even number of overlapping nonidentity factors. The fifteen entries are distinct and exhaust all nonidentity labels.

[Mub4GaloisFieldContextuality.lean](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/127b1519ded2786543d727ecb666dcdf079c1795/lean4/Mub4GaloisFieldContextuality.lean)

## OWE-3129 · MUB inversion

In each basis the centered projectors have Gram matrix I−J/d of rank d−1. Different bases have orthogonal centered spans, which together fill the d²−1 traceless dimensions. Taking the trace pairing of ΣpP−I with P_c,k gives p_c,k plus d cross-basis sums of 1/d minus 1. Thus it agrees with ρ on every projector, and their spanning property gives equality.

[tfq_0404_mub_tomography_inversion.md](../../tfqm/derivations/25_mub/tfq_0404_mub_tomography_inversion.md) · [tfq_0159_mub_tomography_and_composition.md](../../tfqm/derivations/21_implementation_core/tfq_0159_mub_tomography_and_composition.md)

## OWE-3130 · Exact density operations

Write positive matrices as positive weighted sums of rational outer products by LDL*. Tensoring two such sums multiplies their weights. Partial trace sums outer products of the component vectors in the traced basis. Mixture, conjugation and a weighted Kraus channel preserve this form, and the usual normalization conditions preserve trace one. Expanding Tr(ρ²) gives Σρᵢᵢ²+Σᵢ≠ⱼ|ρᵢⱼ|². The plus state has two off-diagonal entries of magnitude 1/2, while I/2 has zero.

[density_matrix.rs](../../../../code/rust/src/tfqm_import/engine/engine_quantum_physics/src/density_matrix.rs)

## OWE-3131 · Exact positivity and split spectrum

Permute a positive diagonal pivot to the first position and complete the Hermitian square. Recurse on the Schur complement and pull witnesses back by the inverse change of basis. A negative diagonal supplies a coordinate witness. With a zero diagonal and nonzero cross entry rotate its phase by its rational conjugate and choose a rational coefficient small enough that the negative linear term dominates the quadratic term. An all-zero pivot row splits off. For distinct split eigenvalues λ the polynomial ∏_{μ≠λ}(A−μI)/(λ−μ) is one on its eigenspace and zero on the others.

[exact_hermitian.rs](../../../../code/rust/src/tfqm_import/engine/engine_quantum_physics/src/exact_hermitian.rs)

## OWE-3132 · Transport of traceless differences

Let t=Tr X₊ and s=Tr Y₊≤t. For t>0 choose any state D and put A=(Y₊+(t−s)D)/t and B=(Y₋+(t−s)D)/t. For P=supp X₊ the two measurement outcomes on X have weights t and −t, giving Y. Both preparation states are positive of trace one, so the displayed sum of positive product Choi matrices has identity output trace. If t=0 both inputs vanish. Equal-norm traceless differences therefore convert both ways, forcing any monotone to be constant on each norm sphere. Positive homogeneity gives c‖X‖₁.

[difference_transport_channel.rs](../../../../code/rust/src/tfqm_import/engine/engine_quantum_physics/src/difference_transport_channel.rs)

## OWE-3133 · The Cabello discrepancy class and a product section

Use the specified parity presheaf: differences of the chosen local base sections give a closed overlap cochain. Changing local sections adds a δ⁰ coboundary. Thus solving δ⁰x=discrepancy tests the named class. For X1, summing the nine odd parity constraints counts each ray twice, an inconsistency. For X2 the checker reconstructs and directly verifies (1,1,0,0). The new Rust regression computes both classes. For binary empirical tables the incidence matrix M of deterministic assignments gives the maximum noncontextual mass by maximizing Σλ subject to Mλ≤e, λ≥0. A matched dual bound y≥0, Mᵀy≥1 certifies the optimum; the contextual fraction is one minus that mass.

[queue_contextuality.rs](../../../../code/rust/tfqm/tests/queue_contextuality.rs) · [ready_followup.rs](../../../../code/rust/tfqm/tests/ready_followup.rs) · [contextuality_obstruction.rs](../../../../code/rust/src/tfqm_import/engine/engine_quantum_physics/src/contextuality_obstruction.rs)

## OWE-3134 · Bell extension by linear feasibility

Make one column of M per complete deterministic assignment, one row per observed setting and outcome, and enter 1 when they agree. A distribution on assignments gives Mλ=e; summing a normalized context forces Σλ=1. Conversely stochastic local responses can be pre-sampled for all settings conditionally on the hidden variable to produce such λ. Infeasibility of Mλ=e, λ≥0 gives y with Mᵀy≥0 and y·e<0, which a checker can replay by dot products alone.

[finite_bell_extension.rs](../../../../code/rust/src/tfqm_import/engine/engine_quantum_physics/src/finite_bell_extension.rs)

## OWE-3135 · A second operational pairing

The three Kraus squares sum to (1+4+4)I/9, so N preserves trace and positivity. Linearity gives frame additivity for each effect sum, and conjugating by H interchanges the equally weighted X,Z terms. On input and effect |0⟩⟨0|, the pairing is (1+4)/9=5/9 while the unmodified pairing is 1. This gives an explicit separating observation alongside the common checks.

[pairing_audit.rs](../../../../code/rust/src/tfqm_import/engine/engine_quantum_physics/src/pairing_audit.rs)

## OWE-3136 · Sharp ancilla bounds

Let b be the largest simple ancilla dimension. The system support of the first k joint eigenvectors has dimension at most kb in a simple system sector by Schmidt decomposition. Projecting onto it captures their total mass, bounded by the first kb marginal eigenvalues by Ky Fan. Thus grouping decreasing marginal eigenvalues into blocks of b majorizes the joint spectrum. Purify each block in the same b-dimensional ancilla on disjoint system supports. The orthogonal subnormalized vectors attain those block masses and purity Σ(block mass)². For a pure joint the marginal has rank at most b in one sector. Measuring its support gives trace distance at least 1 minus the best top-b mass; normalizing that truncation attains the bound. Apply grouping within each central sector before sorting.

[ancilla_capacity.rs](../../../../code/rust/src/tfqm_import/engine/engine_quantum_physics/src/ancilla_capacity.rs)

## OWE-3137 · Weighted rational Kraus representation

Vectorizing each K gives J=Σw vec(K)vec(K)*, hence PSD. Its output partial trace is the transpose of Σw K*K and must equal I exactly, including for rectangular maps. Conversely rational Hermitian elimination writes J as a sum of rank(J) positive weighted outer products. Reshape these vectors into Kraus matrices. Equality on all input matrix units determines the channel. Zero padding and orthogonal mixing of unweighted columns preserve J. In the literal square-root construction each active nonzero rational K needs √w in ℚ(i), equivalent to w a rational square; discard zero columns. Trace and isometric inclusion give J=I₂ and a rank-one Choi matrix respectively.

[exact_channel.rs](../../../../code/rust/src/tfqm_import/engine/engine_quantum_physics/src/exact_channel.rs)

## OWE-3138 · A rational Kraus-rank obstruction

Multiplication gives H*H=3I. The Choi range is the line spanned by vec(H), so any single unweighted Kraus matrix would equal cH and require 3|c|²=1. In a rational sum of two squares the 3-adic valuation is even since divisibility of a²+b² by 3 implies divisibility of both a,b by 3. This excludes 1/3. The coefficients (1+i)/3 and 1/3 instead have squared norms 2/9 and 1/9, implementing the channel jointly.

[exact_channel.rs](../../../../code/rust/src/tfqm_import/engine/engine_quantum_physics/src/exact_channel.rs)

## OWE-3139 · Coherence and partial transposition

Index the joint matrix by (i,a),(j,b). Summing entries on a=b or i=j implements the two partial traces. Exchanging a and b alone defines partial transpose over ℚ(i), which preserves trace and Hermiticity and can lose positivity. Tensor, channel and purity formulas follow by the exact outer-product argument in OWE-3130. In particular the two states with populations (1/2,1/2) have purities 1 and 1/2.

[density_matrix.rs](../../../../code/rust/src/tfqm_import/engine/engine_quantum_physics/src/density_matrix.rs)

## OWE-3141 · Stabilizer distance

Use binary symplectic Pauli labels modulo phase. Commuting with every generator is membership in S⊥, and logical triviality is membership in their binary span S. Enumerate strings by increasing support size, testing those two conditions; k=n−rank(S) tolerates redundant generators. The five generator lists in ready_intake give (n,k,d)=(9,1,3),(4,2,2),(7,1,3),(5,1,3),(3,1,1). For correction the differences E*F of candidate errors must also be tested: X and Y on one site have product proportional to Z, omitted by the restricted {X,Y} alphabet of the bit-flip code.

[ready_intake.rs](../../../../code/rust/tfqm/tests/ready_intake.rs) · [stabilizer_code_distance.rs](../../../../code/rust/src/tfqm_import/engine/engine_quantum_physics/src/stabilizer_code_distance.rs)

## OWE-3142 · Five-qubit weight enumerators

The four cyclic five-qubit stabilizers span 16 binary labels, 15 of weight four. Their 64-element symplectic orthogonal has B_w equal to the coefficient of tʷ in ((1+3t)⁵+15(1+3t)(1−t)⁴)/16 by the character sum for membership in S⊥. Expansion yields (1,0,0,30,15,18). Here 1+3·5=16=2⁵⁻¹ and 5−1=2(3−1), saturating Hamming and Singleton. With the zero stabilizer the transform is (1+3t)⁶⁴, hence the full counts.

[stabilizer_code_distance.rs](../../../../code/rust/src/tfqm_import/engine/engine_quantum_physics/src/stabilizer_code_distance.rs)

## OWE-3143 · Ranks on finite ray tables

Construct A from basis membership and B from the independent symmetric coordinates of each normalized projector. Frame laws solve Af=1. Trace-one forms map into that affine space with dimension rank(B)−1. Rational elimination gives dimensions 7,9,9 on the Cabello prefixes and 9 on Peres, equal to the corresponding projection dimensions. Binary elimination on the full tables has ranks 8 and 14 and produces an inconsistent augmented row. For the displayed ρ₂, trace=1, its first 2×2 minor is −1/16 and its form on (2,1,0,0) is −1/2. The frame-function replay evaluates every ray on both lists.

[test_e2e_frame_function_control.py](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/127b1519ded2786543d727ecb666dcdf079c1795/code/python/tests/test_e2e_frame_function_control.py) · [quantum_import_finite_maps.rs](../../../../code/rust/src/tfqm_import/engine/engine_quantum_physics/src/quantum_import_finite_maps.rs)

## OWE-3144 · Exact tomography in dimensions two to four

At each declared complete MUB family the projector Gram matrix has the within-basis δ and cross-basis 1/d entries. The spanning argument of OWE-3129 works over the specified cyclotomic field at its chosen complex embedding and gives the exact inverse ΣpΠ−I for d=2,3,4. For supplied tables test per-basis normalization and Hermiticity, then PSD at the designated real place; inversion alone only returns a trace-one operator.

[tomography.rs](../../../../code/rust/src/tfqm_import/engine/engine_quantum_physics/src/tomography.rs)

## OWE-3145 · Passed over · Trace-norm convention

On the trace-zero trace-norm unit ball, X=diag(−1/2,1/2) maximizes Tr(diag(0,1)X) at 1/2. In general the dual value is half the spectral diameter by subtracting the midpoint scalar. The full diameter is the dual of half the trace norm. The target mixes the two conventions without specifying the change of unit.

[trace_norm_certificate.rs](../../../../code/rust/src/tfqm_import/engine/engine_quantum_physics/src/trace_norm_certificate.rs)

## OWE-3146 · PPT thresholds

Partial transpose of the maximally entangled projector is swap/d. The isotropic mixture has antisymmetric eigenvalue (1−dF)/(d(d−1)); the symmetric eigenvalue is nonnegative. This gives equality at F=1/d and strict negativity at the rational increment. In the two-qubit p parametrization the minimum eigenvalue is (1−3p)/4. The Bell-diagonal spin-flip formula gives concurrence max(0,2λmax−1)=max(0,(3p−1)/2), yielding 0,0,1/4,1 at the stated points.

[pfp_quantum-1.map.json](../tfqm_pfprust_2026-11-11/units/pfp_quantum-1.map.json) · [bell_state.rs](../../../../code/rust/src/tfqm_import/engine/engine_quantum_physics/src/bell_state.rs)

## OWE-3147 · Passed over · Normalized population map needs a map class

For normalized projective weights a linear map with proportional mixing rows can give constant output weights wherever it is defined. For example (x,y)↦(x+y,x+y) gives (1/2,1/2) on its domain. A proof of row sparsity needs the precise domain and totality or a fixed norm-preserving map class. The ratio obstruction is sound: 3 is not a Gaussian rational norm, whereas 2=N(1+i) is not a rational square.

[pfp_quantum-1.map.json](../tfqm_pfprust_2026-11-11/units/pfp_quantum-1.map.json) · [qm_060_superposition_as_the_quotient_fiber.md](../../16_finite_qm_structure/sources/qm_060_superposition_as_the_quotient_fiber.md)

## OWE-3148 · Power-rule normalizers

Use ψ=(1,1,0) and rotate the last two basis axes by the rational 3–4–5 rotation. At the shared first ray the denominators become 2 and 1+(3/5)ᵖ+(4/5)ᵖ. For positive p the latter decreases strictly through 2 at p=2. Parseval gives basis independence there. In dimension two the perpendicular ray is unique. For ψ=e₁ the diagonal is forced to (1,0). On r=(3,4)/5 the first-power value 3/7 forces Re ρ₁₂=1/14. On s=(4,3)/5 the quadratic prediction is 124/175 against 4/7, independent of the invisible imaginary entry. The real representative has determinant −1/196.

[power_rule_outcomes.rs](../../../../code/rust/src/tfqm_import/engine/engine_quantum_physics/src/power_rule_outcomes.rs)

## OWE-3149 · Parity on the rational unit sphere

Squares modulo four are 0,1. A primitive integer representative of square norm has precisely one odd coordinate. Orthogonal representatives cannot have the same odd coordinate by their dot product modulo two. Thus exactly one of a frame has odd third coordinate. Axis values force diagonal (0,0,1). The rays (0,3,4) and (0,4,3) respectively force 24ρ₂₃=−16 and 24ρ₂₃=16, an inconsistent system already inside the proposed six rays.

[born_effect_valuation.py](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/127b1519ded2786543d727ecb666dcdf079c1795/code/python/src/qm/born_effect_valuation.py)

## OWE-3150 · Rational LDL certificates

Complete the square at any positive pivot and recurse on the smaller rational Schur complement. Lift a negative-direction certificate through the same invertible change of variables. A negative diagonal terminates immediately. If a zero diagonal has cross term z≠0, the form on eᵢ+t eⱼ has a nonzero linear part and a quadratic remainder, allowing a rational t of suitable sign and small magnitude. Over ℚ(i) multiply the second basis vector by the conjugate cross entry first. Remove an identically zero row. These steps terminate and produce either the weighted Gram sum or a strict witness.

[born_effect_valuation.py](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/127b1519ded2786543d727ecb666dcdf079c1795/code/python/src/qm/born_effect_valuation.py)

## OWE-3151 · Passed over · Functional evaluated outside its domain

For i≠j the matrix unit Eⱼᵢ is not symmetric. The real symmetric extension cannot be evaluated there. Its representing entry is L(Eᵢⱼ+Eⱼᵢ)/2. Additivity on positive rational operators does yield the representation after this repair.

[born_effect_valuation.py](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/127b1519ded2786543d727ecb666dcdf079c1795/code/python/src/qm/born_effect_valuation.py)

## OWE-3152 · Symmetric part of a sector form

Evaluate the disjoint-support defect on eᵢ,eⱼ to get Gᵢⱼ+Gⱼᵢ=0. The symmetric part is diagonal; permutation invariance makes each diagonal value constant on its orbit and transitivity gives one orbit. For a Hermitian form the further test on eᵢ,i eⱼ kills the imaginary cross term. The diagonal (1,2) violates the exchange, the matrix with diagonal 2 and off-diagonal 1 violates additivity, and imaginary off-diagonal i passes real tests only.

[inner_product_uniqueness.py](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/127b1519ded2786543d727ecb666dcdf079c1795/code/python/src/qm/inner_product_uniqueness.py)

## OWE-3153 · Fine extension by a separator

For each outcome b of B_y let u,v be the two observed masses for A₀=1 and A₁=1 on that slice, and let w=P(b). The unknown common mass t_b for both ones lies in [max(0,u+v−w),min(u,v)]. Sum these bounds over b to obtain an interval for each y. Intersection requires two cross inequalities; expanding maxima and minima gives precisely cell positivity and the eight odd-sign CHSH inequalities on compatible data. Choose a point in the intersection and split it within the two slice intervals. The resulting triple tables share the A₀,A₁ marginal. Multiply them conditionally on that marginal, using zero on a zero-mass slice. Summing recovers all four pairs.

[bell_separator_extension.py](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/127b1519ded2786543d727ecb666dcdf079c1795/code/python/src/qm/bell_separator_extension.py)

## OWE-3154 · Clock and shift commutators

On eⱼ let X advance the index modulo d and Z multiply by ωʲ. Then ZXeⱼ=ωXZ eⱼ even on wraparound because ωᵈ=1. Commuting powers gives ωᵃᵇ, equal to 1 exactly when d divides ab since the residue of x has exact order d in ℤ[x]/(xᵈ−1). A change of frame preserves multiplication and the central commutator whenever that frame is invertible in its declared coefficient extension.

[advanced_targets.py](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/127b1519ded2786543d727ecb666dcdf079c1795/code/python/src/qm/advanced_targets.py) · [context_parity.py](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/127b1519ded2786543d727ecb666dcdf079c1795/code/python/src/qm/context_parity.py)

## OWE-3155 · An indefinite finite-frame witness

The first two coordinates of v=(2,1,0,0) give vᵀρv=−1+1/2=−1/2, whereas Trρ=1. For each normalized Cabello ray use vᵀρv/(vᵀv); direct evaluation on the 18 rays gives nonnegative weights, and summing the four orthogonal projectors gives I on every basis. The projectors span the real symmetric matrices, making this indefinite real representative unique. Even a complex PSD representative would have PSD real part on real vectors.

[test_e2e_frame_function_control.py](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/127b1519ded2786543d727ecb666dcdf079c1795/code/python/tests/test_e2e_frame_function_control.py) · [frame_function.py](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/127b1519ded2786543d727ecb666dcdf079c1795/code/python/src/qm/frame_function.py) · [frame_function.rs](../../../../code/rust/src/tfqm_import/qm/campaigns/frame_function.rs)

## OWE-3156 · Tiles unextendible product basis

For a product x⊗y orthogonal to all five tiles, choose for each tile a zero local overlap on the left or right. In each of the 32 partitions the assigned local vectors on at least one side span dimension three, forcing x or y to vanish. Each tile pair has a zero local overlap, so their normalized projectors are orthogonal. Their complement Π has rank four. Its real product projectors are fixed by partial transposition. Thus ρ=Π/4 is positive, normalized, PPT and satisfies 4ρ²=ρ. A separable decomposition would put a nonzero product vector in its range, contradicting the partition test.

[higher_entangle.py](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/127b1519ded2786543d727ecb666dcdf079c1795/code/python/src/qm/higher_entangle.py)

## OWE-3158 · A scalar commutator despite zero trace

The product rule gives D(xf)−xDf=f before reduction and differentiation preserves the ideal (xᵖ). Therefore [D,X] acts identically on the p-dimensional quotient. This is compatible with cyclicity of the trace because p=0 in the field. Taking c=1 in this representation exhibits the necessity of a nonzero dimension scalar in the obstruction.

[weyl_ccr_residual.py](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/127b1519ded2786543d727ecb666dcdf079c1795/code/python/src/qm/weyl_ccr_residual.py) · [heisenberg.rs](../../../../code/rust/src/engine_lie_theory/src/heisenberg.rs)

## OWE-3159 · Passed over · Symmetric matrix units

The midpoint formula can extend the valuation to symmetric operators, but L(Eⱼᵢ) is undefined off the diagonal. Testing both symmetric off-diagonal entries together gives 2ρᵢⱼ=L(Eᵢⱼ+Eⱼᵢ). A second linear extension to unrestricted matrices would have to be stated separately.

[born_effect_valuation.rs](../../../../code/rust/src/tfqm_import/qm/born_effect_valuation.rs)

## OWE-3160 · Passed over · Hermitian matrix units

Neither Eᵢⱼ nor iEᵢⱼ for i≠j is Hermitian. For a real-linear trace pairing use Eᵢⱼ+Eⱼᵢ and i(Eᵢⱼ−Eⱼᵢ). The first evaluation gives twice the real part and the second a signed twice-imaginary part. The displayed evaluations on individual nonsymmetric units have no value in the stated domain.

[born_hermitian_valuation.rs](../../../../code/rust/src/tfqm_import/qm/born_hermitian_valuation.rs)

## OWE-3161 · Six-ray obstruction

For a non-all-even triple of square norm exactly one entry is odd by reduction modulo four. Its position cannot coincide for orthogonal rays. Applying a putative form to the three axes fixes its diagonal at (0,0,1). Its value on (0,3,4) forces ρ₂₃=−2/3, while (0,4,3) forces ρ₂₃=2/3. Thus parity is normalized on every frame of this sphere and has no quadratic representative.

[born_effect_valuation.rs](../../../../code/rust/src/tfqm_import/qm/born_effect_valuation.rs)

## OWE-3162 · A three-valued rational frame function

Reduce primitive representatives modulo four. The 56 admissible residues contain at least one odd coordinate. The sign compares equality of two odd residues, which multiplication by any odd unit preserves. Enumerate unordered triples with repetition and keep those with all three dot products zero modulo four. For all 256 remaining triples the three signs sum to zero, as replay.py checks. Every actual frame reduces to such a triple. Axes force diagonal 1/3 and eᵢ+eⱼ force off-diagonal −1/3, contradicting the required value on (1,1,1).

[replay.py](replay.py) · [pointwise_vs_uniform_note.md](../../tfqm/derivations/10_finite_qm_core/pointwise_vs_uniform_note.md)

## OWE-3163 · Operator additivity excludes exotic ray laws

For positive rational Hermitian A set L(A)=n v(A/n) with integer n large enough to make A/n an effect. Refining to a common multiple and adding equal small effects proves independence of n and additivity. Extend by differences to all Hermitian matrices. Pairing with the diagonal and the two Hermitian off-diagonal coordinate directions gives a representing Hermitian matrix. Thus on vv*/(v*v) the value is v*ρv/(v*v). The nonquadratic exoticQi3 and residuals with the proved tomography contradiction cannot occur. This uses finite sums only. A nonnegative normalized frame law without operator additivity is exhibited by exoticQi3.

[BornGaussianTomographyReduction.lean](../../../../lean4/BornGaussianTomographyReduction.lean) · [pointwise_vs_uniform_note.md](../../tfqm/derivations/10_finite_qm_core/pointwise_vs_uniform_note.md) · [qi3_lean_replay.json](../ready_intake_25/qi3_lean_replay.json)

## OWE-3164 · Finite frame functions and tomography

Let B map a symmetric form to the vector of projector traces. Every basis sums to I, so trace-one forms lie inside Af=1. For the six- and nine-basis Cabello tables, and the Peres table, rank B=10 and the constraint nullity is 9. The inclusion between affine spaces of dimension nine is equality; the zero kernel on Sym₄ makes the form unique. The three-basis prefix has rank B=8, giving seven affine dimensions and a nontrivial kernel. The rational row-rank calculations work unchanged over the reals.

[test_e2e_frame_function_control.py](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/127b1519ded2786543d727ecb666dcdf079c1795/code/python/tests/test_e2e_frame_function_control.py) · [frame_function_finite_map.md](../../tfqm/derivations/10_finite_qm_core/sources/frame_function_finite_map.md) · [finite_quantum_mechanics.md](../../10_finite_qm_core/sources/finite_quantum_mechanics.md)

## OWE-3165 · Finite positivity gap on two configurations

Evaluating the stated matrix on integer v=(a,b,c,d) gives (b²+c²−ab+bd)/2. The finite-frame replay checks its sign on each of the 18 and 24 rays; dividing by the positive squared norm gives the ray weight. Each tetrad sums to Trρ₂=1. The vector (2,1,0,0) gives −1/2, as does the negative-direction test for this matrix. The separate symmetric pseudo-state cited in the target has its own eigenvalue witness; this computation makes no inference about the eigenvalues of ρ₂ from that other witness.

[test_e2e_frame_function_control.py](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/127b1519ded2786543d727ecb666dcdf079c1795/code/python/tests/test_e2e_frame_function_control.py) · [frame_function_finite_map.md](../../tfqm/derivations/10_finite_qm_core/sources/frame_function_finite_map.md) · [finite_quantum_mechanics_proofs.md](../../tfqm/derivations/10_finite_qm_core/sources/finite_quantum_mechanics_proofs.md)

## OWE-3166 · Cabello vertex spectra

View each ray as an edge joining its two tetrads. A vertex has independent positive-support incidence columns: a dependence permits perturbations of either sign. A leaf forces its only edge to have weight one and exhausts both endpoints. Other connected support components have minimum degree two and, by column independence, at most as many edges as vertices. They are cycles; even cycles have an alternating dependence, odd cycles force weight one half. Thus it suffices to enumerate doubled edge weights 0,1,2, test all tetrads, and retain independent supports. Solving the ten projector coordinates and computing exact characteristic polynomials gives multiplicities 24,72,2,48. Their least roots are respectively −1/2,(1−√2)/2,−1/2,(1−√3)/4. All 146 are indefinite.

[replay.py](replay.py) · [finite_quantum_mechanics.md](../../10_finite_qm_core/sources/finite_quantum_mechanics.md)

## OWE-3167 · Peres 33 and the bounded search

Make a Boolean variable per ray. Orthogonal pairs forbid simultaneous ones; every orthogonal triad additionally requires at least one. Branch on unset variables, propagating each forbidden pair and each singleton remaining in a triad. A contradiction at every leaf proves infeasibility by exhaustive binary case splitting. The exact Peres and conductor-12 tests exercise the specified finite searches. The conductor result concerns only the generated bounded configurations.

[ready_intake.rs](../../../../code/rust/tfqm/tests/ready_intake.rs) · [context_thresholds.rs](../../../../code/rust/src/tfqm_import/qm/campaigns/context_thresholds.rs)

## OWE-3168 · Dimension in the trace obstruction

By cyclic invariance Tr(AB−BA)=0; taking the trace of λI gives nλ=0. For positive n in characteristic zero this implies λ=0. The p-dimensional derivative/shift pair of OWE-3105 realizes λ=1 in characteristic p; taking direct sums also gives every positive dimension divisible by p.

[weyl_ccr_residual.rs](../../../../code/rust/src/tfqm_import/qm/campaigns/weyl_ccr_residual.rs)

## OWE-3169 · Permutation symmetry of a Gram readout

The difference q(u+v)−q(u)−q(v) is the symmetric cross term. Taking distinct coordinate axes kills all its off-diagonal entries, including both real and imaginary components when complex probes are allowed. Permutation invariance then identifies diagonal entries orbit by orbit. A diagonal (1,2) witnesses loss of transitivity or exchange invariance; I+J gives a nonzero mixed defect; [[1,i],[−i,1]] passes real disjoint probes and fails the imaginary one.

[inner_product_uniqueness.rs](../../../../code/rust/src/tfqm_import/qm/inner_product_uniqueness.rs)

## OWE-3170 · Nonquadraticity on all rational directions

First remove the common factor of two to obtain a primitive-at-two representative. Any further odd rescaling preserves the pair sign. The modulo-four census of OWE-3162 covers every orthogonal triple and gives average weight one third. Fitting the three axes and three positive pair sums fixes the symmetric matrix with diagonal 1/3 and off-diagonal −1/3. Its unnormalized value on the all-ones vector is −1, whereas the prescribed weight times its norm squared is 1.

[replay.py](replay.py) · [tfq_1055_fq_gleason_qi3_frame_functions.md](../../tfqm/derivations/10_finite_qm_core/tfq_1055_fq_gleason_qi3_frame_functions.md)

## OWE-3171 · Passed over · Tomography applies to forms

The nine rays determine a Hermitian form given its nine real values. The Gaussian-rational exoticQi3 weight-one frame function fits the corresponding Hermitian form on the nine probes and differs on another ray. A frame-function law on orthogonal triples alone therefore does not propagate that agreement. Linear additivity on operators would suffice.

[BornGaussianTomographyReduction.lean](../../../../lean4/BornGaussianTomographyReduction.lean) · [tfq_1055_fq_gleason_qi3_frame_functions.md](../../tfqm/derivations/10_finite_qm_core/tfq_1055_fq_gleason_qi3_frame_functions.md) · [tfq_1060_fq_born_qi3_continuum_completion.md](../../tfqm/derivations/10_finite_qm_core/tfq_1060_fq_born_qi3_continuum_completion.md)

## OWE-3172 · Two Cabello counts

The support criterion and exact enumeration of OWE-3166 give 146 vertices. Classifying by the count of edges of weight one gives 50 with none, 36 with one, 36 with two and 24 with three, hence 50+96. The characteristic-polynomial classes give a second partition: the class with two copies of eigenvalue −1/2 has 2 members, the class with the simple quadratic t²−t−1/4 has 72, and the other two classes together have 24+48=72.

[replay.py](replay.py) · [tfq_1016_fq_cabello_frame_polytope_146.md](../../tfqm/derivations/10_finite_qm_core/tfq_1016_fq_cabello_frame_polytope_146.md)

## OWE-3173 · Ordered-field linear programming and repair

Eliminate a variable by keeping its zero-coefficient rows and combining every lower bound with every upper bound by nonnegative multipliers. A solution of the reduced system lifts by choosing any point between the largest lower and smallest upper bounds, or an available one-sided endpoint. A final impossible constant inequality lifts instead to a Farkas multiplier. Applying elimination to the primal objective coordinate gives a closed interval or ray of attainable values. A feasible dual bounds it above; the multipliers forming its tight upper endpoint give Gᵀu=c, u≥0 with equal objective (the zero objective admits u=0). Split the cochain residual into two nonnegative parts. Its dual is Dᵀy=0, |y|≤w. On the oriented triangle the residual sums to one. Each indicated coordinate unit attains cost one and y=(1,1,1) certifies it; equal thirds uniquely minimize squared norm.

[pgw-sn-e08-weighted-l1-duality.md](../../tfqm/derivations/independent/pgw-sn-e08-weighted-l1-duality.md) · [WeightedL1Duality.lean](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/127b1519ded2786543d727ecb666dcdf079c1795/lean4/WeightedL1Duality.lean)

## OWE-3174 · Universal rational-ray normalization

The weight depends only on the primitive modulo-four residue up to multiplication by a unit. replay.py exhausts all 256 unordered orthogonal residue triples, including repeated residues, and verifies sign sum zero. Therefore Σ(1+sign)/3=1 on arbitrary actual rational frames. The six coordinate and pair-sum rays force the matrix of OWE-3170, and the seventh ray contradicts it. The residue proof covers unbounded ray coordinates.

[replay.py](replay.py) · [fq-gap-born-uniqueness-gleason-rays.md](../../tfqm/derivations/independent/fq-gap-born-uniqueness-gleason-rays.md) · [BornRationalRayObstruction.lean](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/127b1519ded2786543d727ecb666dcdf079c1795/lean4/BornRationalRayObstruction.lean)

## OWE-3175 · A finite obstruction to binary ray weights

Take one primitive representative up to sign in the integer cube of radius two. Direct dot products give 49 rays, 138 orthogonal pairs and 26 internal orthogonal triples. Every orthogonal pair extends by its integer cross product, so any global assignment must satisfy the pair inequalities even when the third ray leaves the box. Exhaustive propagation and two-way branching in replay.py gives no solution with both constraint families. Each deletion control has a solution. Restriction of any Gaussian-rational assignment would yield a forbidden assignment on the same real rays.

[replay.py](replay.py) · [fq-gleason-qi3-frame-functions.md](../../tfqm/derivations/independent/fq-gleason-qi3-frame-functions.md) · [BornGaussianRationalNoColouring.lean](../../../../lean4/BornGaussianRationalNoColouring.lean)

## OWE-3176 · Quotient repair by support functions

The raw norm is the support function of DᵀK_w. Applying the cochain LP dual to minimize over u imposes Aᵀy=0, giving the support function of DᵀB_w. Compact rational polytopes agree exactly when all their support values agree. Inclusion one way is automatic; the other is tested on projections of the box vertices. A separating functional x for a missing vertex gives a strict gap and an optimal repair u exists by finite LP. Raw zero means Dx=0 and quotient zero means Dx∈im A, so equivalence is im D∩im A={0}. Descent along d₀ requires Dd₀=0 before quotienting and columns of Dd₀ in im A afterwards, equivalently Dd₀=AG.

[gamma_reconciliation.rs](../../../../code/rust/src/engine_functional/src/gamma_reconciliation.rs)

## OWE-3177 · Three action verdicts

Take a nonempty compatible-model family and collect the truth values of admissibility of u. Its possible images are {false}, {true} and {false,true}. These are respectively excluded, established and unresolved. In the third case a compatible model witnessing true immediately refutes exclusion.

[QueueTerms.lean](../../../../lean4/Reasoning/QueueTerms.lean)

## OWE-3178 · Sound pruning at a fixed horizon

Suppose a successful plan of length at most h in the true model begins with u. Its remaining path is a continuation witness for u in that compatible model. This contradicts the pruning premise that every compatible model lacks any such continuation. The quantifier order is essential: different models can have different successful plans.

Native owner `DER-16376`. [QueueTerms.lean](../../../../lean4/Reasoning/QueueTerms.lean) · [QueueTerms.json](QueueTerms.json)

## OWE-3179 · One impossible transition cannot prune an action

Use states s,g,b and a single action u at s. Let every compatible model put all its u mass on g and zero on b, with g the goal. The transition s→b is universally excluded and the one-step plan u succeeds. The witness persists on adding more compatible models with the same two transition facts.

[CW-05.map.json](../legacy_2026-11-10/units/CW-05.map.json)

## OWE-3180 · Registered bit-shadow arithmetic

The current native declaration ds_qm072_bit_shadow_q1_q4_obstruction_and_p7_c10_bloch_refutation states the finite accounting directly. Complement mass is p+(tot−p)=tot. The listed sign choices give equal starting squares and distinct readout sums 2,−2,0. The two unit controls have squared norm one, while doubling the listed coordinate yields four. These are precisely the finite integer witnesses in the declaration. The older missing-registration observation no longer requires a duplicate theorem.

[DerivationDagQMClosure.lean](../../../../lean4/DerivationDagQMClosure.lean)

## OWE-3181 · Finite norm-square normalization

For nonnegative rational squared norms nᵢ with T=Σnᵢ>0, division by T gives unit sum and entries in [0,1]. It preserves zero, positivity, ordering and ties. Substituting nᵢ=wᵢ proves the lift redundancy pointwise. Scaling every entry by c>0 cancels; equal normalized profiles conversely imply proportional inputs by the ratio of totals, and a unit-sum profile normalizes to itself. BornNormalizationLaws supplies the finite-index normalization, support and order lemmas and BornRedundancy supplies the scalar-ray classification. Together these establish the paper’s rational certificate under the current repository names.

[BornNormalizationLaws.lean](../../../../lean4/WitnessedDifference/BornNormalizationLaws.lean) · [BornRedundancy.lean](../../../../lean4/BornRedundancy.lean) · [qm_020_born_normalization_and_conditional_hilbert_lift.md](../../08_l1_to_l2/sources/qm_020_born_normalization_and_conditional_hilbert_lift.md)

## OWE-3182 · Sign average of a weighted shadow

Put aᵢ=conj(uᵢ)ψᵢ. In the uniform average of |Σsᵢaᵢ|² over all 2ⁿ sign lists, diagonal terms appear 2ⁿ times. For each i≠j flip just sign i; this fixed-point-free involution pairs equal opposite off-diagonal terms. Thus the average is Σ|uᵢ|²|ψᵢ|², including n=0. The integer coefficient identity is already formalized as rademacher_sign_average; clearing denominators and adding the identities for real and imaginary parts gives the Gaussian-rational case.

[ShadowPhaseBlindDescent.lean](../../../../lean4/WitnessedDifference/ShadowPhaseBlindDescent.lean)

## OWE-3183 · Passed over · Bridge declarations pending

The Theorem 7 paper names density coarsenings, local-pair obstructions and diagnostic quotient maps under QLevelLGGRBridge. The two-input mixing witness verifies one obstruction only. This batch has no checked construction of the full named bridge and leaves the target open.

[qm_020_born_normalization_and_conditional_hilbert_lift.md](../../08_l1_to_l2/sources/qm_020_born_normalization_and_conditional_hilbert_lift.md)

## OWE-3184 · Equal weights, unequal Hadamard observations

Both sign choices have two components of squared magnitude 1/2. Multiplying by H gives ((1±1)/2,(1∓1)/2), hence distinct output weights (1,0) and (0,1). Any function on input weights must give the same value on this common input, which contradicts either proposed prediction.

[CW-05.map.json](../legacy_2026-11-10/units/CW-05.map.json)

## OWE-3185 · Passed over · Independent 51-case homology census pending

The cell boundary [2] gives the familiar ℤ/2 example and [p] gives the Moore torsion example. These calculations do not check the identification of all 51 case complexes or supply independent Smith forms on each. No full 51-case comparison was verified in this batch.

[PFP-44.map.json](../legacy_2026-11-10/units/PFP-44.map.json)

## OWE-3186 · Triangle parity under two kinds of flips

A vertex bit adds to the two edges it meets. Their sum around the triangle changes by twice the sum of the three vertex bits, zero in 𝔽₂. All eight vertex choices preserve odd parity. Each of six independent half-edge flips occurs once in the cycle sum. Toggling a fixed half-edge pairs the 64 choices into 32 opposite-parity pairs.

[10_post_seal_checks.py](../../01_pregenesis/der_19/evidence/minimal_chain/10_post_seal_checks.py)

## OWE-3187 · Cost of choosing a slot convention

For a slot assignment h the new holonomy is 1+Σh over six slots modulo two. The kernel of the nonzero sum map has dimension five, giving 32 even choices that preserve the original holonomy and 32 odd choices that cure it. The three-bit vertex image repeats each bit twice and lies entirely in that kernel. The post-seal replay obtains the same counts.

[10_post_seal_checks.py](../../01_pregenesis/der_19/evidence/minimal_chain/10_post_seal_checks.py)

## OWE-3188 · Permutation-invariant strict orders

If a strict order has a comparable pair x<y, irreflexivity gives x≠y. The transposition exchanging x and y belongs to Sym(M), so invariance gives y<x. Transitivity gives x<x, a contradiction. Hence the only invariant strict partial order is empty on every carrier of the stated size.

[10_post_seal_inventory.md](../../01_pregenesis/der_19/evidence/minimal_chain/10_post_seal_inventory.md)

## OWE-3189 · Pairwise different minimal marking regimes

From the empty-form two-datum regime add one k-ary form and the one instance (1,…,1), k≥1. The context plugging its hole with 1 succeeds and with 0 fails. With only one edit there is either no form or no instance, so separability needs at least two edits. Any isomorphism preserves the arity of the unique form, separating all different k. The replay also checks all ten pairs through k=5.

[3_regime_deletions.py](../../01_pregenesis/der_19/evidence/minimal_chain/3_regime_deletions.py)

## OWE-3190 · Infinitely many tied responses

For each positive integer k, markK(k) adds the form and a single marked tuple. The response length μ₁ counts items, independent of the tuple length, so every such response costs two and separates 0 from 1. Arity is invariant under relabeling and takes arbitrarily many values. The two-item lower bound of OWE-3189 shows these are ties at the minimum.

[3_regime_deletions.py](../../01_pregenesis/der_19/evidence/minimal_chain/3_regime_deletions.py)

## OWE-3191 · From many holes to one

To compare filling all holes by x versus all by y, replace one occurrence at a time. A changed Boolean result at the endpoints forces a change at an adjacent pair in this finite sequence. Freezing the other entries gives a separating one-hole context. The reverse implication uses the one-hole context itself. Enumeration across the 8,424 well-formed regimes of the forcing script gives zero separability mismatches.

[5_forcing_checks.py](../../01_pregenesis/der_19/evidence/minimal_chain/5_forcing_checks.py)

## OWE-3192 · The Pareto minimum on empty-form regimes

On R2L and R2F a separating response must add a form and an instance, and some used form has positive arity. Thus the item and new-form arity costs are at least two and one. A unary mark attains both bounds at once. The forcing replay also checks the declared context-cost version at its minimum. On these two carriers every coordinatewise increasing ordering selects the same minimum cost.

[5_forcing_checks.py](../../01_pregenesis/der_19/evidence/minimal_chain/5_forcing_checks.py)

## OWE-3193 · Passed over · Inconsistent context-cost comparison

Already in the displayed starting regime, the single-hole context F(x,2) succeeds at 0 and fails at 1 because its instance set is {(0,2)}. The named pair is already separated. The cited cost comparison also needs a common context-count convention for the retained binary contexts. This fixture cannot support the stated argument for minimal separating updates.

[7_adversary.md](../../01_pregenesis/der_19/evidence/minimal_chain/7_adversary.md)

## OWE-3194 · Minimal distinct-readout terms

Substitute d(a)=0 and d(p)=1 into 0≠1. Congruence now rules out a=p. Dropping the first equality lets a=p have common value 1; dropping the second lets them have common value 0. Dropping distinctness admits a singleton codomain and a singleton source with both names equal. Each deletion has a model falsifying both conclusions.

Native owner `DER-16377`. [QueueTerms.lean](../../../../lean4/Reasoning/QueueTerms.lean) · [QueueTerms.json](QueueTerms.json)

## OWE-3195 · Asymmetric protected separation

In sRev the unique protected directed pair is (1,0), so protection holds in that order and fails on reversal. Separation by different predicate truth values is symmetric because inequality is symmetric. Equality of the two relations would make protection symmetric on this pair. The fixture refutes the proposed characterization.

[occurrence_ladder.md](../../01_pregenesis/foundation_notes/occurrence_ladder.md)

## OWE-3196 · Collapse profiles on two vertices

D₂ has one directed edge between the Boolean points. S₂ also has its reverse. Identifying the endpoints of either orientation under f means precisely f(false)=f(true). Therefore existence of a collapsed edge is the same predicate on every map out of Bool for both carriers.

[zero_equivalence.md](../../01_pregenesis/foundation_notes/zero_equivalence.md)

## OWE-3217 · Which readout words force two points

In Ωᵣ the reported enumeration covers the carrier and may repeat points. For FT or TF its two listed elements differ by their Boolean values and exhaust the carrier. Conversely any word of length other than two has a realization on one distinct point per position, whose carrier has that length (including the empty word). A constant word of length two also has a singleton realization with its point repeated. These alternatives exhaust the observations.

[route-foundation-fable.answer.md](../../01_pregenesis/owe_05/evidence/der_9150/route-foundation-fable.answer.md)

## OWE-3218 · Orienting full links between two-pole scopes

Swapping the poles of one of two scopes exchanges parallel and crossed pairings without altering its local two-point data. On a graph K, label each full pairing by its swap bit. Choose a bit at each vertex, giving each edge the XOR of its endpoints. These are precisely the faithful edge labelings: integrate along a spanning forest and check each chord, whose cycle parity must vanish. One common flip per connected component leaves all edge labels fixed, so there are 2^(|K|−c) distinct faithful pairing patterns for |K| vertices.

[route-foundation-fable.answer.md](../../01_pregenesis/owe_05/evidence/der_9150/route-foundation-fable.answer.md)

## OWE-3219 · Three classes from two faithful scopes

Start with {a₁,b₁} and {a₂,b₂}. Impose only a₁~a₂. The quotient classes are {a₁,a₂}, {b₁}, {b₂}. Each local map is injective, and the quotient contains three distinct classes. Thus local faithfulness alone cannot bound the global quotient by two.

[route-foundation-fable.answer.md](../../01_pregenesis/owe_05/evidence/der_9150/route-foundation-fable.answer.md)

## OWE-3220 · A faithful quotient with no Boolean orientation

The three listed links are disjoint pairs, so no equivalence class contains both poles of any one scope. If a colouring assigned complementary local values, following links around the triangle would give the three successive pole flips and return to the starting colour complemented. No Boolean value equals its complement.

[route-wave1-sol-adversary.answer.md](../../01_pregenesis/owe_05/evidence/der_9150/route-wave1-sol-adversary.answer.md)

## OWE-3221 · Equivariance of link constraints

Let σ permute endpoints by the selected local swaps. For each link (u,v), f(u)=f(v) iff (f∘σ⁻¹)(σu)=(f∘σ⁻¹)(σv). Paths of links transport term by term, hence equivalence classes correspond bijectively. Pullback has inverse composition with σ; it bijects the entire sets of admissible colourings. Existence, nonexistence, and universal or existential comparisons across colourings follow under the same relabeling.

[QueueTerms.lean](../../../../lean4/Reasoning/QueueTerms.lean)

## OWE-3222 · Unique free partner on two points

Let a≠b cover X. A fixed-point-free map must take a to b, since its only alternatives are a,b, and likewise b to a. Apply the cover to any x and substitute. Thus two such swaps agree at every x without a choice of ordering on the unordered pair.

Native owner `DER-16378`. [QueueTerms.lean](../../../../lean4/Reasoning/QueueTerms.lean) · [QueueTerms.json](QueueTerms.json)

## OWE-3223 · Constructive point comparison

Given two covering points a,b and a proof a≠b, split the supplied alternatives x=a or x=b, then y=a or y=b. Equal cases give equality by substitution and the two mixed cases give inequality by the supplied proof or its symmetry. This constructs the proposition x=y ∨ x≠y from the cover, without installing decidable equality as data.

Native owner `DER-16379`. [QueueTerms.lean](../../../../lean4/Reasoning/QueueTerms.lean) · [QueueTerms.json](QueueTerms.json)

## OWE-3224 · Transport of comparison declarations

Carry the declared endpoints, links and compared pair by the same bijection σ of local poles. Composition with its inverse sends every admissible reading to an admissible reading on the transported declaration and preserves its values on the compared endpoints. The inverse sends each witness back. Consequently the existence of a separating reading and agreement under all readings are preserved, including when the admissible family is empty.

[QueueTerms.lean](../../../../lean4/Reasoning/QueueTerms.lean)

## OWE-3225 · Unitary closure of population reports

On row k the output population contains a term 2Re(Uₖᵢ conjugate(Uₖⱼ)ρᵢⱼ) for each i<j. Test pure states supported on i,j with phases ±1 and ±i; the four diagonals agree, so closure forces both real and imaginary parts of that coefficient to vanish. Each row therefore has just one nonzero entry, of unit modulus by unitarity. Orthogonality forces distinct columns. Conversely phases cancel on diagonals and the permutation alone updates populations.

[astra_proposals.answer.md](../../03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md)

## OWE-3226 · Gap bound for a constant phase

Take c>0 and a unit scalar phase, and let P project onto ker A of the finite PSD operator. A annihilates Pa. Expand a−Pa in an orthonormal eigenbasis with positive eigenvalues λⱼ. The squared norm of E is c²Σλⱼ²|aⱼ|²≥c²λ₊²‖a−Pa‖². It vanishes exactly when the complement vanishes. For A=0 the kernel statement holds identically; the positive-gap estimate concerns a nonempty positive spectrum.

[astra_proposals.answer.md](../../03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md)

## OWE-3227 · A joint for deterministic binary edge laws

An edge requires X_v−X_u=b_uv in 𝔽₂ almost surely. In a finite nonnegative normalized joint some assignment has positive mass; on every edge it must satisfy that equality. Hence b=dx. Conversely fix one solution x and add a fair common bit per connected component. Each edge then receives the two required assignments with weight one half and all others with zero.

[astra_proposals.answer.md](../../03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md)

## OWE-3228 · Conditional-product reconstruction

Let μ(x,s),ν(s,y) share σ(s). For positive σ put J=μν/σ and put J=0 otherwise; a zero separator mass makes the entire corresponding nonnegative marginal slices zero. Summing over x or y recovers ν or μ exactly. Reconstructing a second time uses the same marginals, giving idempotence. The signed difference from any original joint has both marginals zero. Equality to J on positive slices is precisely conditional independence, with zero slices forced.

[astra_proposals.answer.md](../../03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md)

## OWE-3229 · Gluing a tree of consistent bags

Induct on the number of finite bags. Remove a leaf L with neighbour B and glue its marginal back to the joint on the smaller tree. Running intersection implies L meets the union of the remaining bags exactly in L∩B. Consistency supplies the same separator law on both sides, so the conditional-product construction preserves the leaf law and the whole previous joint. One bag is the base case; an empty separator gives an ordinary product.

[astra_proposals.answer.md](../../03_finite_obstruction/evidence/action_projection_research/astra_proposals.answer.md)

## OWE-3230 · Two tests for a linear refinement

Write R=sp, Q=I−R with ps=I. Every vector is spx+Qx and pQ=0. If pA factors through p it kills Q; conversely pAQ=0 gives the induced update pAs. The section image is ker Q, hence invariance means QAs=0. The two cross blocks RAQ and QAR vanish exactly when the two conditions hold, equivalently when A commutes with R.

[debate-r1-b.answer.md](../../03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md)

## OWE-3231 · Translate tables over a finite abelian group

For each oriented edge the support condition is x_v−x_u=c_uv in G. Choose any positive-mass assignment of a nonnegative joint; every constraint holds there, so c is a coboundary. Given a potential x, add an independent uniform group element to every component (one shared value throughout it). Each permitted edge pair occurs with probability 1/|G| and forbidden pairs have mass zero.

[debate-r1-b.answer.md](../../03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md)

## OWE-3232 · Poincaré gap for the classical-branch residual

Under the Hamilton–Jacobi and amplitude transport equations the Schrödinger residual reduces, up to a unit phase and sign, to (ℏ²/2m)Δa. On a connected compact boundaryless manifold subtracting the spatial mean removes the constant mode. Expand in eigenfunctions of −Δ; every remaining eigenvalue is at least λ₁. Squaring, integrating and taking square roots gives the stated L² bound. More generally one subtracts the projection onto all componentwise constants.

[debate-r1-b.answer.md](../../03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md)

## OWE-3233 · Coercivity off the kernel

Let P be the kernel projector and Q=I−P. Since KP=0, Ka=KQa. For a symmetric nonnegative K with positive gap λ on the complement, λ‖Qa‖²≤⟨Qa,KQa⟩≤‖Qa‖‖Ka‖. Divide for Qa≠0 and take the zero case directly. This gives the claimed estimate on the operator domain.

[debate-r1-b.answer.md](../../03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md)

## OWE-3234 · Affine zero sets and fixed sets

If an affine map vanishes on B it vanishes on any finite affine combination of points of B, since the coefficients sum to one. If aff(B)=W this exhausts W, so a proper B cannot be its exact zero set. Apply the same fact to T−id to rule out an affine map with exactly B as its fixed set, in particular an affine idempotent.

[debate-r1-b.answer.md](../../03_finite_obstruction/evidence/action_projection_research/debate-r1-b.answer.md)

## OWE-3235 · Exact classical branch on a closed connected space

For an exact classical-action branch the residual requires Δa=0. Integrating aΔa by parts on the compact boundaryless space gives ∇a=0. Normalization and the choice of positive amplitude fix its spatially constant value in time. Transport now gives ΔS=0; the globally single-valued real phase likewise has zero gradient. Hamilton–Jacobi reduces to V=−∂ₜS, spatially constant. Connectedness is used for a single constant; the argument runs separately on each connected component.

[debate-r2-a.answer.md](../../03_finite_obstruction/evidence/action_projection_research/debate-r2-a.answer.md)

## OWE-3236 · No affine positive Bell section

Each of the 16 deterministic reports fixes all four one-site outcomes, forcing any nonnegative joint over the 16 assignments to be its unique point mass. A positive section on the whole local set must send those reports to all 16 simplex vertices. They span affine dimension 15; the image of an affine map from the eight-dimensional report space has dimension at most eight. This contradiction proves the obstruction.

[debate-r2-a.answer.md](../../03_finite_obstruction/evidence/action_projection_research/debate-r2-a.answer.md)

## OWE-3237 · Imaginary coherence in population descent

The row (1,i)/√2 gives first output population (ρ₁₁+ρ₂₂+iρ₂₁−iρ₁₂)/2. For real symmetric states the mixed terms cancel, giving 1/2 independently of the input. For the two states with ρ₁₂=±i/2 the first output is respectively 1 and 0. Both inputs have diagonal (1/2,1/2), so real probes alone miss the failure of complex population closure.

[debate-r2-b.answer.md](../../03_finite_obstruction/evidence/action_projection_research/debate-r2-b.answer.md)

## Where to start the next batch

Of the next 500 ready-queue IDs, OWE-3238 through OWE-3787, 149 explicitly cite an existing check. For 44 of those rows a cited local file contains at least one of its named Lean theorems or Rust functions. The shortlist keeps the original queue position, target ID, path and names found. It is a starting point for comparing hypotheses and conclusions. Text matching misses renamed declarations and cannot establish a discharge. [44 candidates in queue order](next_500_candidates.tsv)

Start with **OWE-3271 through OWE-3275**. All five targets name declarations in the same LGGR file. Recompiling the file under Lean 4.33.0 and querying the five declarations succeeded, with only `propext` and `Quot.sound` reported. Their statements and source attribution can now be reviewed together before registering owners. [LggrVIII.lean](../../../../dag/derivations/09_information/lggr_collision_recovery/source/lean4/LggrVIII.lean)
