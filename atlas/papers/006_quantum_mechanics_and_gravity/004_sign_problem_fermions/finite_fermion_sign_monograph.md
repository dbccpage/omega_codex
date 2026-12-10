# The finite fermion sign

This is the one reading surface for `fermion_sign_problem.md`, `the_problem_of_the_fermion_sign.md`, `fermion_sign_on_finite_graphs.md`, `theory_of_finite_fsp.md`, `theory_of_finite_fsp.jsonl`, and `theory_of_finite_fsp_audit.jsonl`. Those six files remain the sources. This monograph is the narrative that joins them.

Every claim below carries one tag.

- **Derived.** Proved, with the scope stated. A proof-checker result is one of the declarations in `lean4/FiniteSignCore.lean` named in the proof-checker section. A prose proof is said to be prose.
- **Witnessed.** Checked by an exact integer or rational computation of a stated finite instance. The figures in the Witnessed section are the values printed by `code/sign_sql/exact_models.py`. A witness is not a proof of a general statement.
- **Supplied.** A definition, a modelling choice, or a result brought in from the literature.
- **Open.** Stated as a target and not established here.
- **Refuted.** Shown false as stated, with the counterexample given.

The derivation file and the audit file do not always give a record the same status. This monograph reports the audit's `audited_status`. It does not treat a derivation-file label as the status of a record the audit lowered, reclassified, or refuted. It does not claim a Python witness, a Rust witness, or a Lean witness for every record in the register.

## The sign belongs to a presentation

A fermionic partition function is a positive number. Its terms need not be. The trace, written as a sum over paths in a chosen basis, can put a negative sign on a path. The presentation is the basis (occupation, one-body eigenbasis, or auxiliary field), the time slicing, and the weights that slicing induces. The sign belongs to that presentation, not to the partition function.

The starting data are **Supplied**. Modes are an exterior algebra: creation is the wedge and annihilation is the interior product, with the canonical anticommutation relations. Choosing the exterior algebra rather than the symmetric algebra is the fermionic postulate. Identifying those modes with spin-1/2 particles needs the spin-statistics theorem, which sits outside this finite setting. A Hamiltonian on those modes is a further admission. The zero operator, free hopping, and the Hubbard operator are distinct Hermitian number-conserving operators on the same modes. Hermiticity, number conservation, the hopping graph, the truncation to one- and two-body terms, and the interaction are admissions.

On an occupation bitmask the hop from mode `a` to mode `b` carries the sign of the number of occupied modes strictly between them. That is the Jordan–Wigner parity of the two steps. The general bijection between spin chains and fermion modes is **Supplied**. The finite check of the hop sign is a fixed instance, not that bijection.

For a finite self-adjoint matrix with diagonal energies and off-diagonal entries `-a_xy (-1)^ε_xy`, the thermal trace is the exponential series of the shifted nonnegative matrix `K`. Every nonzero closed term has sign `(-1)` to the sum of the parities along the path. That series identity is **Derived** in prose. The sign of a term is a property of the supplied magnitudes, parities, and basis. Trotter error is a separate step.

The average sign in a declared presentation is the signed sum divided by the absolute mass, `Z / Z_abs`. The free-energy gap defined by that ratio is a definition (**Supplied**). For independent samples from the absolute weights, the variance of the sign mean is `(1 - ⟨Sign⟩²) / M_s`, so a relative error `ε` needs `M_s` at least `(1 - ⟨Sign⟩²) / (ε² ⟨Sign⟩²)`. That sample-complexity bound is **Derived** in prose, and it concerns direct reweighting only. Exponential decay of the average sign in `βN` is a hypothesis, not a theorem. `Z_abs` is an operational ensemble, not in general a physical bosonic system.

## A diagonal gauge clears negative hops when every configuration cycle is even

Multiplying basis vectors by `±1` changes the sign of an off-diagonal entry `H_xy` by the product of the two vertex signs. A diagonal sign gauge that makes every off-diagonal entry nonpositive exists exactly when every closed cycle of the configuration graph carries an even number of positive entries. For general graphs this is the balance theorem for signed graphs (**Supplied**, Harary 1953).

On one triangle and one 4-cycle the same split is **Derived** in the proof checker. An odd cycle of positive edges admits no diagonal gauge that clears them, and it admits no 2-coloring. An even cycle of positive edges admits the alternating gauge, and it admits a 2-coloring. The declarations are `odd_cycle_obstructs_positive_diagonal_gauge`, `even_cycle_admits_positive_diagonal_gauge`, `odd_cycle_obstructs_two_coloring`, and `even_cycle_admits_two_coloring` in `FiniteSignCore`.

The absence of a cycle in the site graph is not the absence of a cycle in the configuration graph. A many-fermion exchange can make a configuration cycle odd on a tree. The three-leaf star on sites `{0,1,2,3}` has edges `{0,1}`, `{0,2}`, `{0,3}` and no site cycle. With two up fermions and one down fermion, in the orbital order that places every up orbital before every down orbital, the occupation Hamiltonian is gauge-obstructed: the signed double cover returns a negative cycle. With one fermion of each spin on the same star there is no same-spin exchange, and a diagonal gauge exists. Both facts are **Witnessed** by `hubbard_star` and `hubbard_star_one_each` in the run below.

The protected half-filled case in that same run is the two-site bond at one up fermion and one down fermion. That sector is half filling on a bipartite graph, and a diagonal gauge exists. The four-site ring at two up and two down is a different presentation of half filling: its occupation graph is gauge-obstructed. Protection is not a property of the particle numbers alone.

A quotient normal form for a fixed labelled graph, zero on a spanning forest and determined by the chord signs, is a normal form for this diagonal switching only. It is not a normal form under arbitrary many-body basis changes. The rational image normal form `N_W` for `x ~ y` iff `x - y` lies in a fixed rational column space is sound, idempotent, and complete for that relation (**Derived** in prose). On the fixed integral image spanned by `(1, 2)` the three laws are a finite proof-checker instance in the existing normal-form file, and that file is not cited here as a physical theorem. `N_W` is not a least-ℓ¹ representative: for that image and `x = (1, 0)` it returns a vector of ℓ¹ norm 2 while the minimum is 1.

## A weight-preserving sign-reversing permutation cancels the signed sum

Let a finite list of configurations carry integer weights, and let a map send the list to itself while reversing each signed weight. The signed sum is zero. One pair is the whole argument: the same weight `w` with signs `s` and `-s` sums to zero. That identity is **Derived** in the proof checker as `weight_preserving_sign_reversing_pair_cancels`. Summing such pairs over a finite orbit is the same identity applied orbit by orbit.

Two limits are also **Derived** in the proof checker. A signed sum can be zero without an equal-weight pairing: the list `[2, -1, -1]` sums to zero, and `2` is not the magnitude of either negative term (`unequal_cancellation`). A cancelling pair need not preserve an observable: `1 + (-1) = 0` while `1·1 + (-1)·(-1) = 2` (`pairing_need_not_preserve_observable`). An observable survives the reduction only if it is invariant under the pairing.

The four-site meron reduction is a finite instance of that cancellation. A breakup graph carries a weight and a list of clusters. Orientations of the clusters are the configurations. Two properties are **Supplied** by the cluster model: every configuration of one graph has the same weight magnitude, and the sign is a character of the cluster flips. A cluster whose flip reverses the sign is a meron. Under those two properties the signed sum over orientations vanishes if any cluster is a meron, and equals the weight times `2^k` otherwise. Summing over graphs leaves only the meron-free graphs, and that reduced sum is nonnegative.

On the spinless periodic chain of four sites, with two repetitions of the checkerboard, eight plaquettes, and `q = 3`, both breakup weights equal 1. The entry point builds every cluster and every orientation, computes each configuration's exchange sign from the occupations, and checks the character law. The signed configuration sum equals the occupation-basis transfer-matrix trace. The transfer trace multiplies the local plaquettes and never reads a cluster label. The printed values are in the Witnessed section. This is one fixture. It does not say how the meron-free count grows with size.

## Half-filled bipartite and attractive auxiliary weights

The auxiliary presentation is **Supplied**. The particle-hole centred interaction is decoupled at each site and time by a discrete field `s = ±1`, coupled to `n_up - n_down` when the interaction is repulsive and to `n_up + n_down - 1` when it is attractive. Each bond factor has diagonal entries `(r + 1/r) / 2` and off-diagonal entries `(r - 1/r) / 2`. The kinetic matrix is the product over the sorted bonds followed by the same product in reverse. The field weight is the product of the two spin determinants of `I + P_σ`, after one positive global scalar is removed. Every input below is rational.

At half filling on a bipartite graph, with fugacity 1, the sublattice signs conjugate the kinetic matrix to its inverse, and the down determinant is the up determinant divided by a positive power of the field parameter. The product of the two determinants is then a square over a positive number, hence nonnegative. That last arithmetic step is **Derived** in prose from the pairing relation. The relation itself is the particle-hole symmetry, present only under those hypotheses. On the four-site ring with two slices, `r = 3/2`, `h = 2`, and fugacity 1, every field weight is nonnegative (**Witnessed**).

For the attractive interaction the field enters both spins with the same sign, so the two matrices agree and the weight is a positive prefactor times a square. That holds on every graph, bipartite or not, and it is again conditional on the attractive symmetry. On the triangle with two slices, `r = 3/2`, `h = 2`, and fugacity `3/2`, every field weight is nonnegative (**Witnessed**).

Outside those symmetries the weights are not protected. Two explicit fields are negative (**Witnessed**). On the four-site ring with four slices, `r = 2`, `h = 8`, and fugacity 2, the field mask 15721 has a positive up determinant and a negative down determinant. On the repulsive triangle with four slices, `r = 2`, `h = 8`, and fugacity 1, the field mask 1281 has the same sign pattern. Each is one field. Neither says how often negative fields occur.

Nonnegative weights remove the sign from this estimator. They do not give fast mixing, a bounded observable variance, or a polynomial cost. An efficient sampler for a stated model family, with input size, cost, variance, and mixing bounds, is **Open**.

The two-site bond with two slices and fugacity `3/2` rebuilds the same sum twice: once as a full Fock-space transfer trace and once as the sum of auxiliary weights, for both signs of the interaction. The two rationals agree (**Witnessed**). That check is a finite reconstruction, not a continuum limit.

## The dichotomy is refuted

The derivation register's last record stated that every finite quantum system either admits a certified sign-eliminating involution found in polynomial time or is an NP-hard sign obstruction. That claim is **Refuted**.

NP-hardness is a property of a family of inputs, not of one system. The free triangle has no equal-weight pairing in the occupation basis: the weights of its negative paths and the weights of its positive paths are disjoint, so no weight-preserving sign-reversing involution exists there. The same Hamiltonian is exactly solvable by one diagonalization in the one-body eigenbasis. A sign-free presentation of that system exists, and it is not a polynomial search for an involution in the occupation basis. Separately, a signed sum can vanish with no pairing at all, which is the checker identity `[2, -1, -1]`. An involution is sufficient for cancellation under the hypotheses above. It is not necessary, and its absence on one finite system is not NP-hardness.

The Troyer–Wiese theorem is **Supplied** from the literature. Deciding a threshold for a three-dimensional `±J` Ising spin glass, which is NP-complete, reduces in polynomial time to estimating the thermal energy of the frustrated quantum model `-∑ J_ij σ^x_i σ^x_j` at a stated inverse temperature and precision. A deterministic polynomial estimator for that family would give P = NP. The cited construction uses `βJ ≥ N ln 2 + ln(12N)`. The earlier quotation `β = 2N ln 2`, `ε = 1/(4N)` is withdrawn as an inaccurate quotation. The explicit quantum model in that theorem is a frustrated spin Hamiltonian, not a proved reduction to the Hubbard model. It is not formalized in this package, and it does not make any one fixed finite system intractable.

## The SQL reading

The historical SQL note writes the same ratio in relational form. The signed sum is `∑ w(γ) σ(γ)`. The absolute mass is `∑ w(γ)`. The average sign is the signed sum divided by the absolute mass. A window `PARTITION BY` the gauge orbit, or by the physical state orbit, is the quotient: two configurations that differ by a diagonal gauge, or two permutations that sit in one unordered orbit, are one class, and the engine aggregates the signed sum and the absolute mass inside that class. Declarative hash shards put those classes in different storage, and they do not change the arithmetic.

The execution plan is the exponential cancellation wall. The aggregate still reads an exponential or factorial number of paths. When the signed sum is much smaller than the absolute mass, a floating-point subtraction loses the signal. The note's own ledger withdraws a polynomial-time SQL solution. Its floating-point common-table-expression sketch is not a model-preserving algorithm. The executable replacement in this package stores rational weights as text, folds them with a greatest-common-divisor reduction, and never decides a sign with a float. The Witnessed section is that computation. Exact SQL on a finite fixture is not an efficient sampler. That sampler remains **Open**.

## What is withdrawn

Section 12 of `the_problem_of_the_fermion_sign.md` withdraws the earlier generalization. Finite fixtures do not establish the same claims for non-abelian gauge theory, anomalies, higher doubles, or fractons. A commutator condition `[H, Ξ] = 0`, an overlap of weight supports, or zero cochain curvature does not by itself establish a sign-reversing, observable-preserving configuration involution.

A Lean name is not a physical certificate. An `rfl` status string is not a physical certificate. A declaration that restates its hypothesis, and a declaration that a status literal equals itself, are not theorems about fermions. The proof-checker section below cites only the four kinds of statement the local file elaborates.

What remains in force is narrower. There are explicit equivalence-class representatives for diagonal gauges, finite rational cancellation certificates, one meron transfer reconstruction, and protected Hubbard determinant identities under the symmetries named above. A finite sign-free representation does not establish an efficient sampler. Continuum Coulomb ground-state hardness for clamped nuclei, with binary or unit charges, stays an external **Supplied** ceiling. No continuum solution, and no generic polynomial-time removal of the sign, is claimed.

## Proof checker

The elaborated module is `lean4/FiniteSignCore.lean`, on the pinned toolchain `leanprover/lean4:v4.33.0`, with no Mathlib import and no `sorry`. The monograph treats only these declarations as proof-checker **Derived** results.

| Declaration | Statement |
| --- | --- |
| `weight_preserving_sign_reversing_pair_cancels` | A weight-preserving sign-reversing pair cancels: `w * s + w * (-s) = 0`. |
| `odd_cycle_obstructs_positive_diagonal_gauge` | An odd cycle of positive edges obstructs every positive diagonal gauge. |
| `even_cycle_admits_positive_diagonal_gauge` | An even cycle of positive edges admits a positive diagonal gauge. |
| `odd_cycle_obstructs_two_coloring` | An odd cycle obstructs every 2-coloring. |
| `even_cycle_admits_two_coloring` | An even cycle admits a 2-coloring. |
| `unequal_cancellation` | `[2, -1, -1]` sums to zero and is not an equal-weight pairing. |
| `pairing_need_not_preserve_observable` | `1 + (-1) = 0` while the paired observable numerator equals 2. |

The pair identity, the unequal sum, and the observable counterexample are adapted from `fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignOrbits.lean` and `fm/lean/Sciences/Physics/Quantum/FermionSign/MeronCharacter.lean`. The cycle statements are the triangle and the 4-cycle of the balance fact. The build does not import the modules named by `FermionSignAll.lean`.

## Witnessed figures

These values are printed by `python code/sign_sql/exact_models.py` with no arguments. A second run prints the same JSON body. The arithmetic uses exact integers and rationals.

The four-site meron configuration sum equals the independent transfer-matrix trace. Both are `912`. The run prints `configurations` `1296` and `negative_configurations` `192`.

| Printed field | Value |
| --- | --- |
| `meron.graphs` | 256 |
| `meron.configurations` | 1296 |
| `meron.negative_configurations` | 192 |
| `meron.zero_meron_graphs` | 199 |
| `meron.invalid_characters` | 0 |
| `meron.signed_partition` | 912 |
| `meron.absolute_partition` | 1296 |
| `meron.reduced_partition` | 912 |
| `meron.average_sign` | 19/27 |
| `meron.staggered_square_numerator` | 36864 |
| `meron.improved_staggered_square_numerator` | 36864 |
| `meron.independent_transfer_trace` | 912 |

The many-fermion star is gauge-obstructed. The same star with one fermion of each spin is not. The protected half-filled bond is not. The same run prints these `diagonal_sign_gauge` booleans.

| Printed field | `diagonal_sign_gauge` | Negative cycle, when one is returned |
| --- | --- | --- |
| `hubbard_open_chain` (4-site path, 2 up, 1 down) | true | none |
| `hubbard_ring` (4-site ring, 2 up, 1 down) | false | 19, 21, 22, 26, 19 |
| `hubbard_half_filled_ring_gauge` (4-site ring, 2 up, 2 down) | false | 51, 53, 54, 58, 51 |
| `hubbard_star` (three-leaf star, 2 up, 1 down) | false | 19, 22, 21, 28, 25, 26, 19 |
| `hubbard_star_one_each` (three-leaf star, 1 up, 1 down) | true | none |
| `hubbard_half_filled_bond_gauge` (two-site bond, 1 up, 1 down) | true | none |

The half-filled bipartite auxiliary ensemble and the attractive auxiliary ensemble are nonnegative. The doped-ring field and the triangle field are negative.

| Printed field | Fields | Negative fields | Average sign | Determinant sum |
| --- | --- | ---: | --- | --- |
| `hubbard_half_filled_auxiliary` | 256 | 0 | 1 | 22320945938881205516859263458115441852161/2136386824197928256960552622882816 |
| `hubbard_attractive_auxiliary` | 64 | 0 | 1 | 557308765039728024001166872319977/251249294865037729606926336 |
| `hubbard_doped_witness` (mask 15721) | 1 | 1 | selected subset only | -11448764643788789633389299083665210593647227349065798614587375/340282366920938463463374607431768211456 |
| `hubbard_frustrated_witness` (mask 1281) | 1 | 1 | selected subset only | -862091447562875338563475227905478168562109375/324518553658426726783156020576256 |

The doped up determinant is `11072073737867929807204939234025/2305843009213693952` and the doped down determinant is `-1034021712177776419381618902295/147573952589676412928`. The triangle up determinant is `2661572208368287551525625/9223372036854775808` and the triangle down determinant is `-323903084369592224375/35184372088832`. The half-filled ring's particle-number expectation is `4`.

The two-site reconstruction prints equal direct and auxiliary sums. Repulsive: `172283601361/21233664`. Attractive: `180365586961/21233664`.

## Derivation register

One entry for each record from the derivation file, joined to the audit row. The status is `audited_status`. An open obligation is quoted when the audit row has one. The derivation file's own status is not repeated beside a row the audit lowered, reclassified, or refuted.

### FSP-DERIV-001

- Name: The Inert Inscription Root <>
- Audited status: DEFINITION

### FSP-DERIV-002

- Name: The Lone Mark and Stratified Root Boundary
- Audited status: ADMITTED_PRIMITIVE

### FSP-DERIV-003

- Name: The Directed Cut D2 and Boundary Antisymmetry
- Audited status: PROVED_LEAN

### FSP-DERIV-004

- Name: The Symmetrized Link S2 and Dual-Branch Preservation
- Audited status: PROVED_LEAN

### FSP-DERIV-005

- Name: Swap-Invariant Predicate Blindness
- Audited status: PROVED_LEAN

### FSP-DERIV-006

- Name: 19-Category Genesis Primitive Substrate
- Audited status: DEFINITION

### FSP-DERIV-007

- Name: S(n) Manifold Architecture and Discrete 4D Bianchi Identities
- Audited status: PROVED_PROSE

### FSP-DERIV-008

- Name: Multi-Scale Retractions and MSS-N Stage Conservation
- Audited status: PROVED_LEAN

### FSP-DERIV-009

- Name: Rational Cochain Complex and Coboundary Nilpotency
- Audited status: DEFINITION

### FSP-DERIV-010

- Name: Banach Quotient Q1 and L1 Defect Residual Phi1
- Audited status: DEFINITION

### FSP-DERIV-011

- Name: Local Green vs. Global Red Residual Dichotomy
- Audited status: PROVED_LEAN

### FSP-DERIV-012

- Name: Deterministic Five-Fold Terminal Routing
- Audited status: DEFINITION

### FSP-DERIV-013

- Name: Admitted U(1) Phase Fiber and Discrete Gauge Holonomy
- Audited status: COMPUTATIONALLY_CHECKED

### FSP-DERIV-014

- Name: Born Normalization and Diagonal Residual Weights
- Audited status: PROVED_LEAN

### FSP-DERIV-015

- Name: Gell-Mann-Hartle Decoherence Matrix Positivity
- Audited status: IMPORTED_ASSUMPTION

### FSP-DERIV-016

- Name: Exact Coarse-Graining Residual and Weak Decoherence
- Audited status: PROVED_LEAN

### FSP-DERIV-017

- Name: Diosi Tensor Composition Objection to Weak Decoherence
- Audited status: IMPORTED_ASSUMPTION

### FSP-DERIV-018

- Name: Canonical Anticommutation Relations (CAR) and Exterior Algebra
- Audited status: PROVED_PROSE
- Open obligation: Mechanize the CAR identities on the exterior algebra; the statistics choice (exterior versus symmetric algebra) is an admitted postulate, and identifying modes with spin-1/2 particles needs the relativistic spin-statistics theorem, outside this finite setting.

### FSP-DERIV-019

- Name: Jordan-Wigner Transformation on 1D Discrete Lattices
- Audited status: COMPUTATIONALLY_CHECKED
- Open obligation: The general Jordan-Wigner bijection c_j = (prod_{k<j} -sigma^z_k) sigma^-_j between spin-1/2 chains and CAR operators is a standard result imported here, not derived or mechanized in this checkout.

### FSP-DERIV-020

- Name: Majorana Mode Decomposition and Clifford Parity Gradings
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: Standard algebra imported, not derived here; the trunk mechanizes only the two-generator case (DS-QM212-MAJORANA-PROBLEM). Parity superselection is a physical postulate, not a consequence of the algebra. MajoranaCliffordParity supplies CAR-conditional self-adjointness, anticommutators, equality of generated complex subalgebras, occupation projections, the signed local parity identity and ordered parity action on supplied common occupation eigenvectors. A formal one-mode positive trace-one density matrix need not commute with parity. The all-mode abstract Clifford identification, source CAR/Fock refinement and occupation-basis completeness remain outside these witnesses; no physical superselection law is inferred.

### FSP-DERIV-021

- Name: Non-Uniqueness of Fermionic Dynamics from CAR Kinematics
- Audited status: PROVED_PROSE
- Open obligation: Hermiticity, number conservation, a locality graph, a one- and two-body truncation and the interaction U remain explicit admissions in every downstream sign record.

### FSP-DERIV-022

- Name: Trotter Path-Sum Expansion and Permutation Parity Signs
- Audited status: PROVED_PROSE
- Open obligation: The sign of a closed term is a property of the supplied magnitudes, parities and representation; vertex sign gauges remove all negative entries exactly when every configuration cycle is even (FSP-SWITCHING-NORMAL-FORM). Trotter slicing and its error are separate.

### FSP-DERIV-023

- Name: The Average Sign Ratio and Free-Energy Defect delta_f
- Audited status: DEFINITION
- Open obligation: Exponential decay in beta N is a hypothesis (Delta f bounded below by a positive constant uniformly in N and beta), not a theorem; Z_abs is an operational absolute ensemble, not in general a physical bosonic system.

### FSP-DERIV-024

- Name: Exponential Sample Complexity and Monte Carlo Variance Blowup
- Audited status: PROVED_PROSE
- Open obligation: Correlated Markov-chain samples, observable numerators and the extensive-gap hypothesis need separate treatment; this bound concerns direct reweighting only, not every estimator or representation.

### FSP-DERIV-025

- Name: Representation Dependence: Frustrated Triangle vs. Diagonal Mode Solvability
- Audited status: COMPUTATIONALLY_CHECKED
- Open obligation: Frustration alone does not imply disjoint weight spectra or hardness (ledger GIN-C4, INV-DISJOINT-SPEC); the general Lean lemma covers only the step from disjoint spectra to no weight-preserving sign-reversing involution.

### FSP-DERIV-026

- Name: The Troyer-Wiese Algorithmic Complexity Theorem
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: This is a worst-case statement about a model family under a precision promise; it is not formalized here, is not a reduction to the Hubbard model, and does not make any fixed finite system or every fermionic Hamiltonian intractable.

### FSP-DERIV-027

- Name: Involution Symmetry Pairings and Fixed-Point-Free Cancellations
- Audited status: PROVED_LEAN
- Open obligation: Summing pairs to get sum_c w(c) sign(c) = 0 on a finite set is a prose orbit-partition step (manuscript Section 4.2), not mechanized; observable numerators need A o tau = A; the involution is sufficient, not necessary (INV-INVOL-CANC).

### FSP-DERIV-028

- Name: Topological Meron Cluster Solutions and Half-Vortex Neutrality
- Audited status: PROVED_LEAN

### FSP-DERIV-029

- Name: Continuous-Time Auxiliary-Field (CT-AUX) GIN Inverted Index
- Audited status: COMPUTATIONALLY_CHECKED
- Open obligation: Pairing is on exact weight fibers of enumerated paths, not a spectator-preserving symmetry (INV-GIN-PARITY); it does not preserve general observables, and path enumeration grows exponentially. CT-AUX update stability for multi-orbital models has no evidence here.

### FSP-DERIV-030

- Name: Bounded Quotient Normal Forms (BQNF) for Sign Packets
- Audited status: PROVED_PROSE
- Open obligation: N_W is not an l1 minimizer (span(1,2), x = (1,0) gives norm 2 versus 1); the quotient norm is a separate exact linear program with a refusal budget (NF-003). A valid YAML contract or routing label is not a normalizer.

### FSP-DERIV-031

- Name: Protected Determinant Positivity for Bipartite Hubbard Models
- Audited status: CONDITIONAL

### FSP-DERIV-032

- Name: Lattice U(1) Gauge Invariance and Plaquette Holonomy
- Audited status: PROVED_LEAN
- Open obligation: Lean: FermionSignU1WilsonAction.fsp_u1_wilson_action states gauge invariance (for every g: V -> U(1) and for every angle shift A_ij -> A_ij + theta_i - theta_j) and nonnegativity for beta_g >= 0, for any vertex type and any finite family of closed paths; the periodic hypercubic lattice (ZMod L)^d is one instance. beta_g >= 0 is required: one self-link plaquette with phase -1 and beta_g = -1 gives S = -2. Links are functions of ordered vertex pairs, so for L <= 2 the two parallel links between neighbours are identified. No fermion-sign consequence, continuum limit, reflection positivity, transfer matrix or non-abelian action is claimed. Audited PROVED_LEAN applies only to the narrowed DAG statement; the source record FSP-DERIV-032 claims strict positivity and a Haar-measure bound, neither established here.

### FSP-DERIV-033

- Name: Wilson Dirac Operator and gamma5-Hermiticity Positivity
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: A single-flavor det D_W can be negative; the JSONL claim that det D_W is nonnegative is only the two-flavor square. The gamma5 adjoint, reality of det D_W, and the two-flavor square for this operator are not Lean theorems in this checkout. Euclidean Clifford data in dimensions 2 and 4 are checked in Lean. An exact check on one periodic 2x2 lattice, mass -1, U(1), finds det = -3.

### FSP-DERIV-034

- Name: Compact QED Vacuum Angle theta and Imaginary Action Signs
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: The record is this four-index Gaussian-integer table. It does not introduce an exponential, a real angle, a plaquette sum, or a Monte Carlo sampler. The source sentence that an added term i theta Q_top multiplies a Boltzmann weight by a complex phase, and that a positive-weight sampler fails for a nonzero angle outside a discrete set, stays an imported reading. AuthorityEffect is None.

### FSP-DERIV-035

- Name: Chiral Anomaly Inflow on Finite Lattices
- Audited status: OPEN
- Open obligation: Construct a regulated chiral boundary determinant whose projector, basis or measure depends on the gauge field (domain-wall or overlap/Ginsparg-Wilson type), derive from the same fermions the bulk Chern-Simons term they induce, and show that the two gauge variations cancel. The fixed-basis Wilson-slab test cannot register an anomaly, because site-matched fixed bases give similarity-invariant determinants; its bare lifted CS candidate is neither induced by the fermions nor well defined on U(1) links (an integer lift of the same links changes it by 1/8). The continuum Callan-Harvey mechanism remains a literature import.

### FSP-DERIV-036

- Name: SU(2) Yang-Mills Link Holonomy and Adjoint Fermions
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: For a single Majorana adjoint flavor the measure is a Pfaffian whose sign can change; reality is not positivity. FermionSignSu2AdjointRealDet.lean establishes the 3x3 SO(3) adjoint representation of unit quaternions, Z_2 center blindness R(-q) = R(q), the antiunitary intertwiner reality identity C conj(D) = D C -> Im(det D) = 0, reality of the 4D lattice adjoint Wilson-Dirac determinant wilsonDiracAdjoint4_det_im_zero, a negative-determinant witness (det = -1 < 0), and the 2x2 and 4x4 skew-symmetric Majorana Pfaffian square identities and sign-flip pairs. Full continuum SU(2) path-integral construction and general 2n x 2n Berezin Grassmann integration remain literature imports.

### FSP-DERIV-037

- Name: 4D SU(3) Staggered Quarks at Non-Zero Chemical Potential mu
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: Standard continuum/thermodynamic QCD chemical-potential sign-problem framework imported; fm/lean/Math/FermionSign/FermionSignQcdChemicalPotentialDet.lean establishes the exact gamma_5-chemical-potential determinant conjugation identity (det D(mu))* = det D(-mu*), reality at mu = 0 and purely imaginary mu = i mu_I, the Hasenfratz-Karsch and Kogut-Susskind staggered operator identities, the explicit SU(3) clock link U = diag(i,i,-1) with Im Tr(U) = 2 != 0, the 6x6 chiral SU(3) determinant witness det D_SU3(2) = 63/8 - 27i and det D_SU3(1/2) = 63/8 + 27i, and the diagonal SU(2) reality contrast; fm/lean/Math/FQCD/StrongCouplingAreaLaw.lean establishes the finite-lattice Matrix (Site x Color x WeylSpinIdx) chemical-potential wrapper D_W(z), the matrix intertwining identity Gamma_5 D_W(z) Gamma_5 = D_W(z^-1)^H, determinant conjugation det D_W(z^-1) = star (det D_W(z)), and phase-quenched determinant positivity det(D_W(z) D_W(z^-1)) = |det D_W(z)|^2 >= 0 (assembledWilsonDiracChemPotMatrix_intertwining_and_phase_quenched_positivity); while checks/independent/fsp-qcd-chemical-potential-det.py checks 1D and 2D staggered SU(3) vs SU(2) lattices.

### FSP-DERIV-038

- Name: Baryon Triality and Polyakov Loop Phase Alignment
- Audited status: OPEN
- Open obligation: State the canonical-ensemble center projection as an identity on a declared lattice model and show which signs it removes; ledger GIN-C10 and GIN-C11 withdraw the fixture reading.

### FSP-DERIV-039

- Name: Imaginary Chemical Potential Analytic Continuation
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: Analytic continuation from imaginary to real mu is an extrapolation, not a sign-free route to real mu; not established in this checkout. FermionSignImaginaryMuRealDet covers arbitrary finite bipartite transport blocks at unit fugacity: staggered adjoint symmetry, determinant reality, two-flavor nonnegativity and positive-mass staggered positivity. Its centerSum_periodic concerns a declared finite center-orbit sum only; it supplies no QCD measure, spin-taste reconstruction, phase transition or analytic-continuation theorem. The full node remains imported.

### FSP-DERIV-040

- Name: 2D Wess-Zumino Lattice Supersymmetry and Supercharge Closure
- Audited status: OPEN
- Open obligation: Full interacting 2D continuum/lattice super-Poincare restoration remains open; fm/lean/Math/FermionSign/FermionSignLatticeWessZuminoSusy.lean establishes the exact Z_2-graded block supercharge algebra (Q(A)^2 = 0, {Q_a, Q_b} = 2 delta_ab H(A, A^dagger), [Gamma_F, H] = 0, [Q, H] = 0), quadratic-form nonnegativity of A^T A and A A^T, supertrace vanishing Tr(Gamma_F H) = 0, exact nonzero-energy boson-fermion eigenstate pairing, the explicit 2-site lattice Wess-Zumino block wz2SiteBlock, and the 3-site discrete cubic Leibniz defect witness (-2 != 0), while checks/independent/fsp-lattice-wess-zumino-susy.py checks 1D and rectangular lattice Wess-Zumino models.

### FSP-DERIV-041

- Name: Nicolai Map: Algebraic Mapping of Interacting Fermions to Free Bosons
- Audited status: OPEN
- Open obligation: Give the lattice model, prove det(d xi / d phi) = det D_F, and treat the sign of det D_F and the multiplicity of the map; Nicolai-map results are model specific in the literature.

### FSP-DERIV-042

- Name: Witten Index and Topological Vacuum Energy Cancellation
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: Pairing is supplied by the shared spectral list; this does not derive that pairing from an arbitrary supercharge, spectral decomposition on a Hilbert space, the analytic exponential trace, or the ground-energy theorem. The full imported Witten-index statement remains open here. Original target retained as an obligation: On a finite-dimensional graded Hilbert space with an exact supercharge Q and H = {Q, Q^dagger}, positive-energy levels pair bosons with fermions, so W = Tr[(-1)^F exp(-beta H)] = n_B(E=0) - n_F(E=0) for every beta, and unbroken supersymmetry has ground energy 0. Prior boundary: Standard result imported; it presupposes an exact lattice supercharge, which FSP-DERIV-040 (2D Wess-Zumino Lattice Supersymmetry and Supercharge Closure) leaves open, and gives no sign-free sampling of Z itself.

### FSP-DERIV-043

- Name: Kitaev Honeycomb Lattice and Exact Emergent Majorana Fermions
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: This is one exact gauge-controlled hopping block. No honeycomb lattice, all plaquette operators, physical gauge projection, global flux-sector sum or sign-free sampling theorem is constructed. Original target retained as an obligation: Kitaev (2006): in the four-Majorana representation of the honeycomb model, the plaquette fluxes W_p commute with H and with each other, and in each flux sector H is quadratic in the c Majoranas with a static Z2 gauge field (after projection to the physical subspace). Prior boundary: A sign-free sampling claim for this representation is not made or checked here; the gauge projection and flux-sector sum must be kept explicit.

### FSP-DERIV-044

- Name: Fractional Quantum Hall Laughlin Braiding and Statistical Phase
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: The statistical exchange phase of Laughlin quasiholes requires the wavefunction, adiabatic transport and Berry connection, plus a branch/continuity convention. The algebraic non-uniqueness does not refute the Arovas-Schrieffer-Wilczek result. Original target retained as an obligation: Arovas-Schrieffer-Wilczek: adiabatic exchange of two quasiholes in the nu = 1/m Laughlin state gives statistical phase theta = pi/m. Prior boundary: No Berry-phase or torus computation is in this checkout; the local module fixes m = 3 and checks numeric constants only (ledger GIN-C16 withdraws its reading).

### FSP-DERIV-045

- Name: Fibonacci Anyon Non-Abelian Fusion and Quantum Gates
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: The JSONL calls d_tau rational, which is false; the claim that braiding avoids sign degradation has no content here. Exact ribbon data are pinned elsewhere in the trunk (TFQ-0050), not in this package.

### FSP-DERIV-046

- Name: BF Gauge Theory and Higher 2-Group Anomaly Cancellation
- Audited status: OPEN
- Open obligation: The result concerns the explicitly defined Z2 cochain model and normalized rephasings. It constructs no BF state sum, 2-group gauge dynamics, knotted-worldsheet amplitude or three-loop braiding observable. No general cancellation or sign-free theorem follows. Original target retained as an obligation: Claimed: in BF theory on finite cell complexes, the Postnikov class in H^3(G, A) governs cancellation of higher 2-group sign anomalies on knotted worldsheets; no BF model, linking computation or cancellation identity exists in this checkout. Prior boundary: Define the finite BF or 2-group gauge model, compute the 3-loop braiding phases and state exactly which weights become nonnegative; ledger GIN-C19 to GIN-C21 withdraw the fixture readings.

### FSP-DERIV-047

- Name: 5D Cobordism Invariants and Topological Boundary Fermion Signs
- Audited status: OPEN
- Open obligation: Only diagonal vertex-sign switching on one three-cycle is classified. No spin bordism group, eta invariant, fermion representation, bulk cancellation or obstruction over all representations is computed. The original cobordism-based intrinsic-sign claim remains open. Original target retained as an obligation: Claimed: a 4D boundary fermion theory with nontrivial invariant exp(2 pi i eta) in Omega_5^Spin(B Z2) has an unremovable sign problem curable only by a 5D bulk; no computation of the bordism group, eta invariant or sign obstruction exists in this checkout. Prior boundary: Relate the anomaly invariant to the sign of a declared finite representation and rule out every representation in a stated class; anomaly-based intrinsic sign results in the literature are class specific.

### FSP-DERIV-048

- Name: 4D Regge Calculus and Deficit Angle Curvature Tensors
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: Areas, angles and the full-turn parameter are declared algebraic data. Geometric realizability, actual triangulation moves, Lorentzian signature, convergence to the Einstein-Hilbert action, and fermion-sign consequences are not established. Original target retained as an obligation: On a 4D triangulation with squared edge lengths, the deficit angle at a hinge h is epsilon_h = 2 pi - sum of dihedral angles at h and the Regge action is S = sum_h A_h epsilon_h; its convergence to the Einstein-Hilbert action under refinement is a literature result imported here. Prior boundary: Regge calculus carries no fermion-sign content in this package; Lorentzian signature, convergence conditions and any sign consequence need separate evidence (ledger GIN-C13).

### FSP-DERIV-049

- Name: Wheeler-DeWitt Hamiltonian Constraint Operator on Triangulations
- Audited status: OPEN
- Open obligation: This is a declared finite-dimensional integer model; its set of integer triples is infinite. It constructs no discrete Wheeler-DeWitt operator, triangulation dynamics, diffeomorphism action, physical state space or continuum limit. Its counterexample concerns an inference from symmetry and a nonzero kernel to positivity or idempotence, not a specified gravitational model. Original target retained as an obligation: Claimed: a discrete Wheeler-DeWitt operator H_perp on spatial triangulations is nonnegative and acts as a projection on diffeomorphism-invariant states; no such operator is constructed here, and the DeWitt supermetric of the continuum constraint is indefinite. Prior boundary: Construct H_perp on a declared finite state space and determine its spectrum; the manuscript separates the constraint H_perp Psi = 0 from thermal Hamiltonians (Section 2.5).

### FSP-DERIV-050

- Name: Pachner Moves 2->4 and 3->3 and Topological Invariance
- Audited status: PROVED_LEAN
- Open obligation: Construct flat fillings by group potentials and boundary triangle cancellation; count them with interior-vertex normalization and sum over the declared exterior family. Remaining scope: The supplied finite group, untwisted flat-connection model, canonical local complexes and compatible finite exterior interface are explicit. No general triangulation/gluing-equivalence or PL-homeomorphism library is formalized; no Regge, twisted/Crane-Yetter, fermion-sign or continuum conclusion follows. Human review remains pending. Historical unnamed partition-function claim remains unsupported.

### FSP-DERIV-051

- Name: Causal Dynamical Triangulations (CDT) and Causal Foliation
- Audited status: OPEN
- Open obligation: Positivity in CDT uses a Wick rotation of a declared action; derive it for a declared finite model and keep numerical phase results as external evidence.

### FSP-DERIV-052

- Name: Dirac-Kaehler Doubling and Spinfoam Boundary Fermion Signs
- Audited status: OPEN
- Open obligation: Evaluate EPRL-FK boundary contractions on a declared finite complex and determine their signs; the taste count is standard and carries no positivity.

### FSP-DERIV-053

- Name: X-Cube Fracton Model on 3D Cubic Foliations
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: Imported literature result; the checkout has no X-cube stabilizer computation, and it has no fermion-sign consequence by itself.

### FSP-DERIV-054

- Name: Sub-Dimensional Mobility Constraints (Lineons and Planons)
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: The claim that these constraints suppress sign-inducing braids has no evidence here and is left open.

### FSP-DERIV-055

- Name: Sub-Dimensional Fermion Sign Elimination along Hinge Lines
- Audited status: COMPUTATIONALLY_CHECKED
- Open obligation: Give a fermionic fracton Hamiltonian, its declared representation and show all path weights nonnegative, including lineons on intersecting hinges; ledger GIN-C24 withdraws the fixture reading.

### FSP-DERIV-056

- Name: The Master Theorem of the Finite Fermion Sign Problem
- Audited status: REFUTED
- Open obligation: The open research content is FSP-EFFICIENT-SAMPLING-OBLIGATIONS: for a stated model family and input encoding, separate exact finite identities, protected sign-free representations, efficient samplers and worst-case hardness.

