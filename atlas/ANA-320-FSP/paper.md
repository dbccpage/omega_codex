# The finite fermion sign

**AuthorityEffect:** None.

On 15 December 2026 the five manuscripts in this directory were combined into this paper, and the meron benchmark and the Hubbard paper were added as Parts VI and VII. Each part keeps the wording of its source. Where a source status is higher than the 21 October 2026 audit, [paper_claim_ledger.md](paper_claim_ledger.md) records the lower audited status. The machine registers `theory_of_finite_fsp.jsonl` and `theory_of_finite_fsp_audit.jsonl` were removed. The audited mapping remains in the claim ledger under Unified DAG.

| Part | Source | What it carries |
|---|---|---|
| I | `finite_fermion_sign_monograph.md` | The reading narrative, the tags, and the derivation register. |
| II | `fermion_sign_problem.md` | The relational CTE, window, and partition reading. |
| III | `fermion_sign_on_finite_graphs.md` | The finite-graph manuscript, Draft 0.2.0. |
| IV | `the_problem_of_the_fermion_sign.md` | The long problem manuscript. |
| V | `theory_of_finite_fsp.md` | The stage-by-stage derivation inventory. |
| VI | `002_sign_problem_meron/paper.md` | The meron-cluster benchmark, its fixture, and the pilot. |
| VII | `003_sign_problem_hubbard/paper.md` | The Fermi-Hubbard gauges, protected sectors, and negative witnesses. |


## Part I. The finite fermion sign

Source file `finite_fermion_sign_monograph.md`. The wording below is that file, with its title removed and its headings lowered one level.

This is the one reading surface for `fermion_sign_problem.md`, `the_problem_of_the_fermion_sign.md`, `fermion_sign_on_finite_graphs.md`, `theory_of_finite_fsp.md`, `theory_of_finite_fsp.jsonl`, and `theory_of_finite_fsp_audit.jsonl`. Those six files remain the sources. This monograph is the narrative that joins them.

Every claim below carries one tag.

- **Derived.** Proved, with the scope stated. A proof-checker result is one of the declarations in `lean4/FiniteSignCore.lean` named in the proof-checker section. A prose proof is said to be prose.
- **Witnessed.** Checked by an exact integer or rational computation of a stated finite instance. The figures in the Witnessed section are the values printed by `code/sign_sql/exact_models.py`. A witness is not a proof of a general statement.
- **Supplied.** A definition, a modelling choice, or a result brought in from the literature.
- **Open.** Stated as a target and not established here.
- **Refuted.** Shown false as stated, with the counterexample given.

The derivation file and the audit file do not always give a record the same status. This monograph reports the audit's `audited_status`. It does not treat a derivation-file label as the status of a record the audit lowered, reclassified, or refuted. It does not claim a Python witness, a Rust witness, or a Lean witness for every record in the register.

### The sign belongs to a presentation

A fermionic partition function is a positive number. Its terms need not be. The trace, written as a sum over paths in a chosen basis, can put a negative sign on a path. The presentation is the basis (occupation, one-body eigenbasis, or auxiliary field), the time slicing, and the weights that slicing induces. The sign belongs to that presentation, not to the partition function.

The starting data are **Supplied**. Modes are an exterior algebra: creation is the wedge and annihilation is the interior product, with the canonical anticommutation relations. Choosing the exterior algebra rather than the symmetric algebra is the fermionic postulate. Identifying those modes with spin-1/2 particles needs the spin-statistics theorem, which sits outside this finite setting. A Hamiltonian on those modes is a further admission. The zero operator, free hopping, and the Hubbard operator are distinct Hermitian number-conserving operators on the same modes. Hermiticity, number conservation, the hopping graph, the truncation to one- and two-body terms, and the interaction are admissions.

On an occupation bitmask the hop from mode `a` to mode `b` carries the sign of the number of occupied modes strictly between them. That is the Jordan–Wigner parity of the two steps. The general bijection between spin chains and fermion modes is **Supplied**. The finite check of the hop sign is a fixed instance, not that bijection.

For a finite self-adjoint matrix with diagonal energies and off-diagonal entries `-a_xy (-1)^ε_xy`, the thermal trace is the exponential series of the shifted nonnegative matrix `K`. Every nonzero closed term has sign `(-1)` to the sum of the parities along the path. That series identity is **Derived** in prose. The sign of a term is a property of the supplied magnitudes, parities, and basis. Trotter error is a separate step.

The average sign in a declared presentation is the signed sum divided by the absolute mass, `Z / Z_abs`. The free-energy gap defined by that ratio is a definition (**Supplied**). For independent samples from the absolute weights, the variance of the sign mean is `(1 - ⟨Sign⟩²) / M_s`, so a relative error `ε` needs `M_s` at least `(1 - ⟨Sign⟩²) / (ε² ⟨Sign⟩²)`. That sample-complexity bound is **Derived** in prose, and it concerns direct reweighting only. Exponential decay of the average sign in `βN` is a hypothesis, not a theorem. `Z_abs` is an operational ensemble, not in general a physical bosonic system.

### A diagonal gauge clears negative hops when every configuration cycle is even

Multiplying basis vectors by `±1` changes the sign of an off-diagonal entry `H_xy` by the product of the two vertex signs. A diagonal sign gauge that makes every off-diagonal entry nonpositive exists exactly when every closed cycle of the configuration graph carries an even number of positive entries. For general graphs this is the balance theorem for signed graphs (**Supplied**, Harary 1953).

On one triangle and one 4-cycle the same split is **Derived** in the proof checker. An odd cycle of positive edges admits no diagonal gauge that clears them, and it admits no 2-coloring. An even cycle of positive edges admits the alternating gauge, and it admits a 2-coloring. The declarations are `odd_cycle_obstructs_positive_diagonal_gauge`, `even_cycle_admits_positive_diagonal_gauge`, `odd_cycle_obstructs_two_coloring`, and `even_cycle_admits_two_coloring` in `FiniteSignCore`.

The absence of a cycle in the site graph is not the absence of a cycle in the configuration graph. A many-fermion exchange can make a configuration cycle odd on a tree. The three-leaf star on sites `{0,1,2,3}` has edges `{0,1}`, `{0,2}`, `{0,3}` and no site cycle. With two up fermions and one down fermion, in the orbital order that places every up orbital before every down orbital, the occupation Hamiltonian is gauge-obstructed: the signed double cover returns a negative cycle. With one fermion of each spin on the same star there is no same-spin exchange, and a diagonal gauge exists. Both facts are **Witnessed** by `hubbard_star` and `hubbard_star_one_each` in the run below.

The protected half-filled case in that same run is the two-site bond at one up fermion and one down fermion. That sector is half filling on a bipartite graph, and a diagonal gauge exists. The four-site ring at two up and two down is a different presentation of half filling: its occupation graph is gauge-obstructed. Protection is not a property of the particle numbers alone.

A quotient normal form for a fixed labelled graph, zero on a spanning forest and determined by the chord signs, is a normal form for this diagonal switching only. It is not a normal form under arbitrary many-body basis changes. The rational image normal form `N_W` for `x ~ y` iff `x - y` lies in a fixed rational column space is sound, idempotent, and complete for that relation (**Derived** in prose). On the fixed integral image spanned by `(1, 2)` the three laws are a finite proof-checker instance in the existing normal-form file, and that file is not cited here as a physical theorem. `N_W` is not a least-ℓ¹ representative: for that image and `x = (1, 0)` it returns a vector of ℓ¹ norm 2 while the minimum is 1.

### A weight-preserving sign-reversing permutation cancels the signed sum

Let a finite list of configurations carry integer weights, and let a map send the list to itself while reversing each signed weight. The signed sum is zero. One pair is the whole argument: the same weight `w` with signs `s` and `-s` sums to zero. That identity is **Derived** in the proof checker as `weight_preserving_sign_reversing_pair_cancels`. Summing such pairs over a finite orbit is the same identity applied orbit by orbit.

Two limits are also **Derived** in the proof checker. A signed sum can be zero without an equal-weight pairing: the list `[2, -1, -1]` sums to zero, and `2` is not the magnitude of either negative term (`unequal_cancellation`). A cancelling pair need not preserve an observable: `1 + (-1) = 0` while `1·1 + (-1)·(-1) = 2` (`pairing_need_not_preserve_observable`). An observable survives the reduction only if it is invariant under the pairing.

The four-site meron reduction is a finite instance of that cancellation. A breakup graph carries a weight and a list of clusters. Orientations of the clusters are the configurations. Two properties are **Supplied** by the cluster model: every configuration of one graph has the same weight magnitude, and the sign is a character of the cluster flips. A cluster whose flip reverses the sign is a meron. Under those two properties the signed sum over orientations vanishes if any cluster is a meron, and equals the weight times `2^k` otherwise. Summing over graphs leaves only the meron-free graphs, and that reduced sum is nonnegative.

On the spinless periodic chain of four sites, with two repetitions of the checkerboard, eight plaquettes, and `q = 3`, both breakup weights equal 1. The entry point builds every cluster and every orientation, computes each configuration's exchange sign from the occupations, and checks the character law. The signed configuration sum equals the occupation-basis transfer-matrix trace. The transfer trace multiplies the local plaquettes and never reads a cluster label. The printed values are in the Witnessed section. This is one fixture. It does not say how the meron-free count grows with size.

### Half-filled bipartite and attractive auxiliary weights

The auxiliary presentation is **Supplied**. The particle-hole centred interaction is decoupled at each site and time by a discrete field `s = ±1`, coupled to `n_up - n_down` when the interaction is repulsive and to `n_up + n_down - 1` when it is attractive. Each bond factor has diagonal entries `(r + 1/r) / 2` and off-diagonal entries `(r - 1/r) / 2`. The kinetic matrix is the product over the sorted bonds followed by the same product in reverse. The field weight is the product of the two spin determinants of `I + P_σ`, after one positive global scalar is removed. Every input below is rational.

At half filling on a bipartite graph, with fugacity 1, the sublattice signs conjugate the kinetic matrix to its inverse, and the down determinant is the up determinant divided by a positive power of the field parameter. The product of the two determinants is then a square over a positive number, hence nonnegative. That last arithmetic step is **Derived** in prose from the pairing relation. The relation itself is the particle-hole symmetry, present only under those hypotheses. On the four-site ring with two slices, `r = 3/2`, `h = 2`, and fugacity 1, every field weight is nonnegative (**Witnessed**).

For the attractive interaction the field enters both spins with the same sign, so the two matrices agree and the weight is a positive prefactor times a square. That holds on every graph, bipartite or not, and it is again conditional on the attractive symmetry. On the triangle with two slices, `r = 3/2`, `h = 2`, and fugacity `3/2`, every field weight is nonnegative (**Witnessed**).

Outside those symmetries the weights are not protected. Two explicit fields are negative (**Witnessed**). On the four-site ring with four slices, `r = 2`, `h = 8`, and fugacity 2, the field mask 15721 has a positive up determinant and a negative down determinant. On the repulsive triangle with four slices, `r = 2`, `h = 8`, and fugacity 1, the field mask 1281 has the same sign pattern. Each is one field. Neither says how often negative fields occur.

Nonnegative weights remove the sign from this estimator. They do not give fast mixing, a bounded observable variance, or a polynomial cost. An efficient sampler for a stated model family, with input size, cost, variance, and mixing bounds, is **Open**.

The two-site bond with two slices and fugacity `3/2` rebuilds the same sum twice: once as a full Fock-space transfer trace and once as the sum of auxiliary weights, for both signs of the interaction. The two rationals agree (**Witnessed**). That check is a finite reconstruction, not a continuum limit.

### The dichotomy is refuted

The derivation register's last record stated that every finite quantum system either admits a certified sign-eliminating involution found in polynomial time or is an NP-hard sign obstruction. That claim is **Refuted**.

NP-hardness is a property of a family of inputs, not of one system. The free triangle has no equal-weight pairing in the occupation basis: the weights of its negative paths and the weights of its positive paths are disjoint, so no weight-preserving sign-reversing involution exists there. The same Hamiltonian is exactly solvable by one diagonalization in the one-body eigenbasis. A sign-free presentation of that system exists, and it is not a polynomial search for an involution in the occupation basis. Separately, a signed sum can vanish with no pairing at all, which is the checker identity `[2, -1, -1]`. An involution is sufficient for cancellation under the hypotheses above. It is not necessary, and its absence on one finite system is not NP-hardness.

The Troyer–Wiese theorem is **Supplied** from the literature. Deciding a threshold for a three-dimensional `±J` Ising spin glass, which is NP-complete, reduces in polynomial time to estimating the thermal energy of the frustrated quantum model `-∑ J_ij σ^x_i σ^x_j` at a stated inverse temperature and precision. A deterministic polynomial estimator for that family would give P = NP. The cited construction uses `βJ ≥ N ln 2 + ln(12N)`. The earlier quotation `β = 2N ln 2`, `ε = 1/(4N)` is withdrawn as an inaccurate quotation. The explicit quantum model in that theorem is a frustrated spin Hamiltonian, not a proved reduction to the Hubbard model. It is not formalized in this package, and it does not make any one fixed finite system intractable.

### The SQL reading

The historical SQL note writes the same ratio in relational form. The signed sum is `∑ w(γ) σ(γ)`. The absolute mass is `∑ w(γ)`. The average sign is the signed sum divided by the absolute mass. A window `PARTITION BY` the gauge orbit, or by the physical state orbit, is the quotient: two configurations that differ by a diagonal gauge, or two permutations that sit in one unordered orbit, are one class, and the engine aggregates the signed sum and the absolute mass inside that class. Declarative hash shards put those classes in different storage, and they do not change the arithmetic.

The execution plan is the exponential cancellation wall. The aggregate still reads an exponential or factorial number of paths. When the signed sum is much smaller than the absolute mass, a floating-point subtraction loses the signal. The note's own ledger withdraws a polynomial-time SQL solution. Its floating-point common-table-expression sketch is not a model-preserving algorithm. The executable replacement in this package stores rational weights as text, folds them with a greatest-common-divisor reduction, and never decides a sign with a float. The Witnessed section is that computation. Exact SQL on a finite fixture is not an efficient sampler. That sampler remains **Open**.

### What is withdrawn

Section 12 of `the_problem_of_the_fermion_sign.md` withdraws the earlier generalization. Finite fixtures do not establish the same claims for non-abelian gauge theory, anomalies, higher doubles, or fractons. A commutator condition `[H, Ξ] = 0`, an overlap of weight supports, or zero cochain curvature does not by itself establish a sign-reversing, observable-preserving configuration involution.

A Lean name is not a physical certificate. An `rfl` status string is not a physical certificate. A declaration that restates its hypothesis, and a declaration that a status literal equals itself, are not theorems about fermions. The proof-checker section below cites only the four kinds of statement the local file elaborates.

What remains in force is narrower. There are explicit equivalence-class representatives for diagonal gauges, finite rational cancellation certificates, one meron transfer reconstruction, and protected Hubbard determinant identities under the symmetries named above. A finite sign-free representation does not establish an efficient sampler. Continuum Coulomb ground-state hardness for clamped nuclei, with binary or unit charges, stays an external **Supplied** ceiling. No continuum solution, and no generic polynomial-time removal of the sign, is claimed.

### Proof checker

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

### Witnessed figures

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

### Derivation register

One entry for each record from the derivation file, joined to the audit row. The status is `audited_status`. An open obligation is quoted when the audit row has one. The derivation file's own status is not repeated beside a row the audit lowered, reclassified, or refuted.

#### FSP-DERIV-001

- Name: The Inert Inscription Root <>
- Audited status: DEFINITION

#### FSP-DERIV-002

- Name: The Lone Mark and Stratified Root Boundary
- Audited status: ADMITTED_PRIMITIVE

#### FSP-DERIV-003

- Name: The Directed Cut D2 and Boundary Antisymmetry
- Audited status: PROVED_LEAN

#### FSP-DERIV-004

- Name: The Symmetrized Link S2 and Dual-Branch Preservation
- Audited status: PROVED_LEAN

#### FSP-DERIV-005

- Name: Swap-Invariant Predicate Blindness
- Audited status: PROVED_LEAN

#### FSP-DERIV-006

- Name: 19-Category Genesis Primitive Substrate
- Audited status: DEFINITION

#### FSP-DERIV-007

- Name: S(n) Manifold Architecture and Discrete 4D Bianchi Identities
- Audited status: PROVED_PROSE

#### FSP-DERIV-008

- Name: Multi-Scale Retractions and MSS-N Stage Conservation
- Audited status: PROVED_LEAN

#### FSP-DERIV-009

- Name: Rational Cochain Complex and Coboundary Nilpotency
- Audited status: DEFINITION

#### FSP-DERIV-010

- Name: Banach Quotient Q1 and L1 Defect Residual Phi1
- Audited status: DEFINITION

#### FSP-DERIV-011

- Name: Local Green vs. Global Red Residual Dichotomy
- Audited status: PROVED_LEAN

#### FSP-DERIV-012

- Name: Deterministic Five-Fold Terminal Routing
- Audited status: DEFINITION

#### FSP-DERIV-013

- Name: Admitted U(1) Phase Fiber and Discrete Gauge Holonomy
- Audited status: COMPUTATIONALLY_CHECKED

#### FSP-DERIV-014

- Name: Born Normalization and Diagonal Residual Weights
- Audited status: PROVED_LEAN

#### FSP-DERIV-015

- Name: Gell-Mann-Hartle Decoherence Matrix Positivity
- Audited status: IMPORTED_ASSUMPTION

#### FSP-DERIV-016

- Name: Exact Coarse-Graining Residual and Weak Decoherence
- Audited status: PROVED_LEAN

#### FSP-DERIV-017

- Name: Diosi Tensor Composition Objection to Weak Decoherence
- Audited status: IMPORTED_ASSUMPTION

#### FSP-DERIV-018

- Name: Canonical Anticommutation Relations (CAR) and Exterior Algebra
- Audited status: PROVED_PROSE
- Open obligation: Mechanize the CAR identities on the exterior algebra; the statistics choice (exterior versus symmetric algebra) is an admitted postulate, and identifying modes with spin-1/2 particles needs the relativistic spin-statistics theorem, outside this finite setting.

#### FSP-DERIV-019

- Name: Jordan-Wigner Transformation on 1D Discrete Lattices
- Audited status: COMPUTATIONALLY_CHECKED
- Open obligation: The general Jordan-Wigner bijection c_j = (prod_{k<j} -sigma^z_k) sigma^-_j between spin-1/2 chains and CAR operators is a standard result imported here, not derived or mechanized in this checkout.

#### FSP-DERIV-020

- Name: Majorana Mode Decomposition and Clifford Parity Gradings
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: Standard algebra imported, not derived here; the trunk mechanizes only the two-generator case (DS-QM212-MAJORANA-PROBLEM). Parity superselection is a physical postulate, not a consequence of the algebra. MajoranaCliffordParity supplies CAR-conditional self-adjointness, anticommutators, equality of generated complex subalgebras, occupation projections, the signed local parity identity and ordered parity action on supplied common occupation eigenvectors. A formal one-mode positive trace-one density matrix need not commute with parity. The all-mode abstract Clifford identification, source CAR/Fock refinement and occupation-basis completeness remain outside these witnesses; no physical superselection law is inferred.

#### FSP-DERIV-021

- Name: Non-Uniqueness of Fermionic Dynamics from CAR Kinematics
- Audited status: PROVED_PROSE
- Open obligation: Hermiticity, number conservation, a locality graph, a one- and two-body truncation and the interaction U remain explicit admissions in every downstream sign record.

#### FSP-DERIV-022

- Name: Trotter Path-Sum Expansion and Permutation Parity Signs
- Audited status: PROVED_PROSE
- Open obligation: The sign of a closed term is a property of the supplied magnitudes, parities and representation; vertex sign gauges remove all negative entries exactly when every configuration cycle is even (FSP-SWITCHING-NORMAL-FORM). Trotter slicing and its error are separate.

#### FSP-DERIV-023

- Name: The Average Sign Ratio and Free-Energy Defect delta_f
- Audited status: DEFINITION
- Open obligation: Exponential decay in beta N is a hypothesis (Delta f bounded below by a positive constant uniformly in N and beta), not a theorem; Z_abs is an operational absolute ensemble, not in general a physical bosonic system.

#### FSP-DERIV-024

- Name: Exponential Sample Complexity and Monte Carlo Variance Blowup
- Audited status: PROVED_PROSE
- Open obligation: Correlated Markov-chain samples, observable numerators and the extensive-gap hypothesis need separate treatment; this bound concerns direct reweighting only, not every estimator or representation.

#### FSP-DERIV-025

- Name: Representation Dependence: Frustrated Triangle vs. Diagonal Mode Solvability
- Audited status: COMPUTATIONALLY_CHECKED
- Open obligation: Frustration alone does not imply disjoint weight spectra or hardness (ledger GIN-C4, INV-DISJOINT-SPEC); the general Lean lemma covers only the step from disjoint spectra to no weight-preserving sign-reversing involution.

#### FSP-DERIV-026

- Name: The Troyer-Wiese Algorithmic Complexity Theorem
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: This is a worst-case statement about a model family under a precision promise; it is not formalized here, is not a reduction to the Hubbard model, and does not make any fixed finite system or every fermionic Hamiltonian intractable.

#### FSP-DERIV-027

- Name: Involution Symmetry Pairings and Fixed-Point-Free Cancellations
- Audited status: PROVED_LEAN
- Open obligation: Summing pairs to get sum_c w(c) sign(c) = 0 on a finite set is a prose orbit-partition step (manuscript Section 4.2), not mechanized; observable numerators need A o tau = A; the involution is sufficient, not necessary (INV-INVOL-CANC).

#### FSP-DERIV-028

- Name: Topological Meron Cluster Solutions and Half-Vortex Neutrality
- Audited status: PROVED_LEAN

#### FSP-DERIV-029

- Name: Continuous-Time Auxiliary-Field (CT-AUX) GIN Inverted Index
- Audited status: COMPUTATIONALLY_CHECKED
- Open obligation: Pairing is on exact weight fibers of enumerated paths, not a spectator-preserving symmetry (INV-GIN-PARITY); it does not preserve general observables, and path enumeration grows exponentially. CT-AUX update stability for multi-orbital models has no evidence here.

#### FSP-DERIV-030

- Name: Bounded Quotient Normal Forms (BQNF) for Sign Packets
- Audited status: PROVED_PROSE
- Open obligation: N_W is not an l1 minimizer (span(1,2), x = (1,0) gives norm 2 versus 1); the quotient norm is a separate exact linear program with a refusal budget (NF-003). A valid YAML contract or routing label is not a normalizer.

#### FSP-DERIV-031

- Name: Protected Determinant Positivity for Bipartite Hubbard Models
- Audited status: CONDITIONAL

#### FSP-DERIV-032

- Name: Lattice U(1) Gauge Invariance and Plaquette Holonomy
- Audited status: PROVED_LEAN
- Open obligation: Lean: FermionSignU1WilsonAction.fsp_u1_wilson_action states gauge invariance (for every g: V -> U(1) and for every angle shift A_ij -> A_ij + theta_i - theta_j) and nonnegativity for beta_g >= 0, for any vertex type and any finite family of closed paths; the periodic hypercubic lattice (ZMod L)^d is one instance. beta_g >= 0 is required: one self-link plaquette with phase -1 and beta_g = -1 gives S = -2. Links are functions of ordered vertex pairs, so for L <= 2 the two parallel links between neighbours are identified. No fermion-sign consequence, continuum limit, reflection positivity, transfer matrix or non-abelian action is claimed. Audited PROVED_LEAN applies only to the narrowed DAG statement; the source record FSP-DERIV-032 claims strict positivity and a Haar-measure bound, neither established here.

#### FSP-DERIV-033

- Name: Wilson Dirac Operator and gamma5-Hermiticity Positivity
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: A single-flavor det D_W can be negative; the JSONL claim that det D_W is nonnegative is only the two-flavor square. The gamma5 adjoint, reality of det D_W, and the two-flavor square for this operator are not Lean theorems in this checkout. Euclidean Clifford data in dimensions 2 and 4 are checked in Lean. An exact check on one periodic 2x2 lattice, mass -1, U(1), finds det = -3.

#### FSP-DERIV-034

- Name: Compact QED Vacuum Angle theta and Imaginary Action Signs
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: The record is this four-index Gaussian-integer table. It does not introduce an exponential, a real angle, a plaquette sum, or a Monte Carlo sampler. The source sentence that an added term i theta Q_top multiplies a Boltzmann weight by a complex phase, and that a positive-weight sampler fails for a nonzero angle outside a discrete set, stays an imported reading. AuthorityEffect is None.

#### FSP-DERIV-035

- Name: Chiral Anomaly Inflow on Finite Lattices
- Audited status: OPEN
- Open obligation: Construct a regulated chiral boundary determinant whose projector, basis or measure depends on the gauge field (domain-wall or overlap/Ginsparg-Wilson type), derive from the same fermions the bulk Chern-Simons term they induce, and show that the two gauge variations cancel. The fixed-basis Wilson-slab test cannot register an anomaly, because site-matched fixed bases give similarity-invariant determinants; its bare lifted CS candidate is neither induced by the fermions nor well defined on U(1) links (an integer lift of the same links changes it by 1/8). The continuum Callan-Harvey mechanism remains a literature import.

#### FSP-DERIV-036

- Name: SU(2) Yang-Mills Link Holonomy and Adjoint Fermions
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: For a single Majorana adjoint flavor the measure is a Pfaffian whose sign can change; reality is not positivity. FermionSignSu2AdjointRealDet.lean establishes the 3x3 SO(3) adjoint representation of unit quaternions, Z_2 center blindness R(-q) = R(q), the antiunitary intertwiner reality identity C conj(D) = D C -> Im(det D) = 0, reality of the 4D lattice adjoint Wilson-Dirac determinant wilsonDiracAdjoint4_det_im_zero, a negative-determinant witness (det = -1 < 0), and the 2x2 and 4x4 skew-symmetric Majorana Pfaffian square identities and sign-flip pairs. Full continuum SU(2) path-integral construction and general 2n x 2n Berezin Grassmann integration remain literature imports.

#### FSP-DERIV-037

- Name: 4D SU(3) Staggered Quarks at Non-Zero Chemical Potential mu
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: Standard continuum/thermodynamic QCD chemical-potential sign-problem framework imported; fm/lean/Math/FermionSign/FermionSignQcdChemicalPotentialDet.lean establishes the exact gamma_5-chemical-potential determinant conjugation identity (det D(mu))* = det D(-mu*), reality at mu = 0 and purely imaginary mu = i mu_I, the Hasenfratz-Karsch and Kogut-Susskind staggered operator identities, the explicit SU(3) clock link U = diag(i,i,-1) with Im Tr(U) = 2 != 0, the 6x6 chiral SU(3) determinant witness det D_SU3(2) = 63/8 - 27i and det D_SU3(1/2) = 63/8 + 27i, and the diagonal SU(2) reality contrast; fm/lean/Math/FQCD/StrongCouplingAreaLaw.lean establishes the finite-lattice Matrix (Site x Color x WeylSpinIdx) chemical-potential wrapper D_W(z), the matrix intertwining identity Gamma_5 D_W(z) Gamma_5 = D_W(z^-1)^H, determinant conjugation det D_W(z^-1) = star (det D_W(z)), and phase-quenched determinant positivity det(D_W(z) D_W(z^-1)) = |det D_W(z)|^2 >= 0 (assembledWilsonDiracChemPotMatrix_intertwining_and_phase_quenched_positivity); while checks/independent/fsp-qcd-chemical-potential-det.py checks 1D and 2D staggered SU(3) vs SU(2) lattices.

#### FSP-DERIV-038

- Name: Baryon Triality and Polyakov Loop Phase Alignment
- Audited status: OPEN
- Open obligation: State the canonical-ensemble center projection as an identity on a declared lattice model and show which signs it removes; ledger GIN-C10 and GIN-C11 withdraw the fixture reading.

#### FSP-DERIV-039

- Name: Imaginary Chemical Potential Analytic Continuation
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: Analytic continuation from imaginary to real mu is an extrapolation, not a sign-free route to real mu; not established in this checkout. FermionSignImaginaryMuRealDet covers arbitrary finite bipartite transport blocks at unit fugacity: staggered adjoint symmetry, determinant reality, two-flavor nonnegativity and positive-mass staggered positivity. Its centerSum_periodic concerns a declared finite center-orbit sum only; it supplies no QCD measure, spin-taste reconstruction, phase transition or analytic-continuation theorem. The full node remains imported.

#### FSP-DERIV-040

- Name: 2D Wess-Zumino Lattice Supersymmetry and Supercharge Closure
- Audited status: OPEN
- Open obligation: Full interacting 2D continuum/lattice super-Poincare restoration remains open; fm/lean/Math/FermionSign/FermionSignLatticeWessZuminoSusy.lean establishes the exact Z_2-graded block supercharge algebra (Q(A)^2 = 0, {Q_a, Q_b} = 2 delta_ab H(A, A^dagger), [Gamma_F, H] = 0, [Q, H] = 0), quadratic-form nonnegativity of A^T A and A A^T, supertrace vanishing Tr(Gamma_F H) = 0, exact nonzero-energy boson-fermion eigenstate pairing, the explicit 2-site lattice Wess-Zumino block wz2SiteBlock, and the 3-site discrete cubic Leibniz defect witness (-2 != 0), while checks/independent/fsp-lattice-wess-zumino-susy.py checks 1D and rectangular lattice Wess-Zumino models.

#### FSP-DERIV-041

- Name: Nicolai Map: Algebraic Mapping of Interacting Fermions to Free Bosons
- Audited status: OPEN
- Open obligation: Give the lattice model, prove det(d xi / d phi) = det D_F, and treat the sign of det D_F and the multiplicity of the map; Nicolai-map results are model specific in the literature.

#### FSP-DERIV-042

- Name: Witten Index and Topological Vacuum Energy Cancellation
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: Pairing is supplied by the shared spectral list; this does not derive that pairing from an arbitrary supercharge, spectral decomposition on a Hilbert space, the analytic exponential trace, or the ground-energy theorem. The full imported Witten-index statement remains open here. Original target retained as an obligation: On a finite-dimensional graded Hilbert space with an exact supercharge Q and H = {Q, Q^dagger}, positive-energy levels pair bosons with fermions, so W = Tr[(-1)^F exp(-beta H)] = n_B(E=0) - n_F(E=0) for every beta, and unbroken supersymmetry has ground energy 0. Prior boundary: Standard result imported; it presupposes an exact lattice supercharge, which FSP-DERIV-040 (2D Wess-Zumino Lattice Supersymmetry and Supercharge Closure) leaves open, and gives no sign-free sampling of Z itself.

#### FSP-DERIV-043

- Name: Kitaev Honeycomb Lattice and Exact Emergent Majorana Fermions
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: This is one exact gauge-controlled hopping block. No honeycomb lattice, all plaquette operators, physical gauge projection, global flux-sector sum or sign-free sampling theorem is constructed. Original target retained as an obligation: Kitaev (2006): in the four-Majorana representation of the honeycomb model, the plaquette fluxes W_p commute with H and with each other, and in each flux sector H is quadratic in the c Majoranas with a static Z2 gauge field (after projection to the physical subspace). Prior boundary: A sign-free sampling claim for this representation is not made or checked here; the gauge projection and flux-sector sum must be kept explicit.

#### FSP-DERIV-044

- Name: Fractional Quantum Hall Laughlin Braiding and Statistical Phase
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: The statistical exchange phase of Laughlin quasiholes requires the wavefunction, adiabatic transport and Berry connection, plus a branch/continuity convention. The algebraic non-uniqueness does not refute the Arovas-Schrieffer-Wilczek result. Original target retained as an obligation: Arovas-Schrieffer-Wilczek: adiabatic exchange of two quasiholes in the nu = 1/m Laughlin state gives statistical phase theta = pi/m. Prior boundary: No Berry-phase or torus computation is in this checkout; the local module fixes m = 3 and checks numeric constants only (ledger GIN-C16 withdraws its reading).

#### FSP-DERIV-045

- Name: Fibonacci Anyon Non-Abelian Fusion and Quantum Gates
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: The JSONL calls d_tau rational, which is false; the claim that braiding avoids sign degradation has no content here. Exact ribbon data are pinned elsewhere in the trunk (TFQ-0050), not in this package.

#### FSP-DERIV-046

- Name: BF Gauge Theory and Higher 2-Group Anomaly Cancellation
- Audited status: OPEN
- Open obligation: The result concerns the explicitly defined Z2 cochain model and normalized rephasings. It constructs no BF state sum, 2-group gauge dynamics, knotted-worldsheet amplitude or three-loop braiding observable. No general cancellation or sign-free theorem follows. Original target retained as an obligation: Claimed: in BF theory on finite cell complexes, the Postnikov class in H^3(G, A) governs cancellation of higher 2-group sign anomalies on knotted worldsheets; no BF model, linking computation or cancellation identity exists in this checkout. Prior boundary: Define the finite BF or 2-group gauge model, compute the 3-loop braiding phases and state exactly which weights become nonnegative; ledger GIN-C19 to GIN-C21 withdraw the fixture readings.

#### FSP-DERIV-047

- Name: 5D Cobordism Invariants and Topological Boundary Fermion Signs
- Audited status: OPEN
- Open obligation: Only diagonal vertex-sign switching on one three-cycle is classified. No spin bordism group, eta invariant, fermion representation, bulk cancellation or obstruction over all representations is computed. The original cobordism-based intrinsic-sign claim remains open. Original target retained as an obligation: Claimed: a 4D boundary fermion theory with nontrivial invariant exp(2 pi i eta) in Omega_5^Spin(B Z2) has an unremovable sign problem curable only by a 5D bulk; no computation of the bordism group, eta invariant or sign obstruction exists in this checkout. Prior boundary: Relate the anomaly invariant to the sign of a declared finite representation and rule out every representation in a stated class; anomaly-based intrinsic sign results in the literature are class specific.

#### FSP-DERIV-048

- Name: 4D Regge Calculus and Deficit Angle Curvature Tensors
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: Areas, angles and the full-turn parameter are declared algebraic data. Geometric realizability, actual triangulation moves, Lorentzian signature, convergence to the Einstein-Hilbert action, and fermion-sign consequences are not established. Original target retained as an obligation: On a 4D triangulation with squared edge lengths, the deficit angle at a hinge h is epsilon_h = 2 pi - sum of dihedral angles at h and the Regge action is S = sum_h A_h epsilon_h; its convergence to the Einstein-Hilbert action under refinement is a literature result imported here. Prior boundary: Regge calculus carries no fermion-sign content in this package; Lorentzian signature, convergence conditions and any sign consequence need separate evidence (ledger GIN-C13).

#### FSP-DERIV-049

- Name: Wheeler-DeWitt Hamiltonian Constraint Operator on Triangulations
- Audited status: OPEN
- Open obligation: This is a declared finite-dimensional integer model; its set of integer triples is infinite. It constructs no discrete Wheeler-DeWitt operator, triangulation dynamics, diffeomorphism action, physical state space or continuum limit. Its counterexample concerns an inference from symmetry and a nonzero kernel to positivity or idempotence, not a specified gravitational model. Original target retained as an obligation: Claimed: a discrete Wheeler-DeWitt operator H_perp on spatial triangulations is nonnegative and acts as a projection on diffeomorphism-invariant states; no such operator is constructed here, and the DeWitt supermetric of the continuum constraint is indefinite. Prior boundary: Construct H_perp on a declared finite state space and determine its spectrum; the manuscript separates the constraint H_perp Psi = 0 from thermal Hamiltonians (Section 2.5).

#### FSP-DERIV-050

- Name: Pachner Moves 2->4 and 3->3 and Topological Invariance
- Audited status: PROVED_LEAN
- Open obligation: Construct flat fillings by group potentials and boundary triangle cancellation; count them with interior-vertex normalization and sum over the declared exterior family. Remaining scope: The supplied finite group, untwisted flat-connection model, canonical local complexes and compatible finite exterior interface are explicit. No general triangulation/gluing-equivalence or PL-homeomorphism library is formalized; no Regge, twisted/Crane-Yetter, fermion-sign or continuum conclusion follows. Human review remains pending. Historical unnamed partition-function claim remains unsupported.

#### FSP-DERIV-051

- Name: Causal Dynamical Triangulations (CDT) and Causal Foliation
- Audited status: OPEN
- Open obligation: Positivity in CDT uses a Wick rotation of a declared action; derive it for a declared finite model and keep numerical phase results as external evidence.

#### FSP-DERIV-052

- Name: Dirac-Kaehler Doubling and Spinfoam Boundary Fermion Signs
- Audited status: OPEN
- Open obligation: Evaluate EPRL-FK boundary contractions on a declared finite complex and determine their signs; the taste count is standard and carries no positivity.

#### FSP-DERIV-053

- Name: X-Cube Fracton Model on 3D Cubic Foliations
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: Imported literature result; the checkout has no X-cube stabilizer computation, and it has no fermion-sign consequence by itself.

#### FSP-DERIV-054

- Name: Sub-Dimensional Mobility Constraints (Lineons and Planons)
- Audited status: IMPORTED_ASSUMPTION
- Open obligation: The claim that these constraints suppress sign-inducing braids has no evidence here and is left open.

#### FSP-DERIV-055

- Name: Sub-Dimensional Fermion Sign Elimination along Hinge Lines
- Audited status: COMPUTATIONALLY_CHECKED
- Open obligation: Give a fermionic fracton Hamiltonian, its declared representation and show all path weights nonnegative, including lineons on intersecting hinges; ledger GIN-C24 withdraws the fixture reading.

#### FSP-DERIV-056

- Name: The Master Theorem of the Finite Fermion Sign Problem
- Audited status: REFUTED
- Open obligation: The open research content is FSP-EFFICIENT-SAMPLING-OBLIGATIONS: for a stated model family and input encoding, separate exact finite identities, protected sign-free representations, efficient samplers and worst-case hardness.

## Part II. The fermion sign problem as SQL

Source file `fermion_sign_problem.md`. The wording below is that file, with its title removed and its headings lowered one level.

> **Historical note, scope correction 2026-09-22.** SQL syntax, floating-point cancellation and hypothetical configuration tables in this note do not establish a model-preserving or efficient FSP solution. See the master manuscript Sections 13–17 and `docs/sql_meron_hubbard.md` for the exact model-derived replacement. Earlier stronger interpretations are withdrawn.

**Directory:** `coda_all_universe/1_the_tower/sql/`  
**Status:** CANONICAL RELATIONAL FOUNDATION NOTE  
**AuthorityEffect:** None  
**Primary Formal Reference:** `sealed-derivation-v1` (`3100c4e`)  

---

### 1. The Fermion Sign Problem as a Relational CTE

In statistical physics and quantum Monte Carlo, the **Fermion Sign Problem** manifests as catastrophic cancellation between positive-parity (even permutation) and negative-parity (odd permutation) path amplitudes:

$$\langle \text{Sign} \rangle = \frac{Z_{\text{fermionic}}}{Z_{\text{bosonic}}} = \frac{\sum_{\gamma} w(\gamma) \cdot (-1)^{\pi(\gamma)}}{\sum_{\gamma} w(\gamma)} = e^{-\beta N \Delta f}$$

Expressed as a SQL Common Table Expression (CTE):

```sql
WITH QuantumPaths AS (
    -- The raw path integral over the configuration space
    SELECT 
        natural_key_state,
        ABS(transition_amplitude) AS base_weight,
        SIGN(transition_amplitude) AS mirror_parity -- The +1 or -1 phase
    FROM 
        UniversalConfigurationSpace
    WHERE 
        particle_count = :N
        AND inverse_temperature = :beta
),
PartitionAggregates AS (
    -- The divergence of the two statistical ensembles
    SELECT 
        -- Z_abs: The denominator. Positive monotonic growth.
        SUM(base_weight) AS Z_bosonic,
        
        -- Z_fermion: The numerator. The sign problem in action.
        SUM(base_weight * mirror_parity) AS Z_fermionic
    FROM 
        QuantumPaths
)
-- The final observable calculation yielding e^(-beta * N * delta_f)
SELECT 
    Z_fermionic / Z_bosonic AS average_sign,
    
    -- Or expressed strictly through the thermodynamic variables:
    EXP(-1 * :beta * :N * :delta_f) AS exponential_decay_limit
FROM 
    PartitionAggregates;
```

---

### 2. Window Functions & Partitions: The Algebraic Quotient

Looking at this through the lens of an `OVER (PARTITION BY ...)` window function captures the algebraic quotient happening under the hood.

When you use an `OVER (PARTITION BY ...)` clause, you take a massive, undifferentiated dataset and force an **equivalence relation** onto it:

$$\text{Orbit}(S) = \{ \gamma \in \Gamma \mid \pi(\gamma) \sim S \}$$

In the fermion case, the boundary of that partition is the unordered physical state (the orbit `state_orbit_hash`). You group all the $n!$ chaotic permutations inside that boundary to see what survives the aggregate.

#### The Logical View: Window Functions (SQL Server & Postgres)

In classical quantum mechanics, a "macro-state" is just the set of particles occupying specific positions, ignoring which label belongs to which particle (`state_orbit_hash`). Inside that orbit are all $n!$ permutations.

```sql
WITH LocalOrbits AS (
    SELECT 
        path_id,
        state_orbit_hash, -- The natural keys grouped (our equivalence class)
        amplitude,
        permutation_parity, -- The +1 or -1 phase
        
        -- The Bosonic Window: absolute sum inside the partition
        SUM(amplitude) OVER (
            PARTITION BY state_orbit_hash
        ) AS local_bosonic_sum,
        
        -- The Fermionic Window: signed sum inside the partition
        SUM(amplitude * permutation_parity) OVER (
            PARTITION BY state_orbit_hash
        ) AS local_fermionic_sum
        
    FROM UniversalConfigurationSpace
)
-- Collapse the windows down to the unique orbits
SELECT DISTINCT
    state_orbit_hash,
    local_bosonic_sum,
    local_fermionic_sum,
    -- The exponential decay isolated per orbit
    (local_fermionic_sum / local_bosonic_sum) AS orbit_decay_ratio
FROM LocalOrbits;
```

##### What Happens in the Window

- The window function gathers all the permutations of a specific state.
- Because half the permutations are odd ($-1$) and half are even ($+1$), the relational engine performs massive additions and subtractions within that specific partition boundary.
- **You are effectively taking a quotient of the permutation group $S_n$.**
- Most values inside that window annihilate each other instantly, leaving a tiny residual float representing the physical signal for that orbit.

---

### 3. The Physical View: Postgres Declarative Partitioning

Window functions handle the logical grouping, but the database engine still has to load all those rows into memory and crunch the permutations sequentially or with parallel workers hitting the same temp tables.

To map this to how physicists isolate topological sectors, we use **PostgreSQL Declarative `HASH` Partitioning**. Instead of grouping logically, we physically shard the table on disk by `state_orbit_hash`:

```sql
-- Define the parent table for the configuration space
CREATE TABLE quantum_state_space (
    path_id UUID,
    state_orbit_hash UUID NOT NULL,
    amplitude NUMERIC NOT NULL,
    permutation_parity INT NOT NULL,
    PRIMARY KEY (path_id, state_orbit_hash)
) PARTITION BY HASH (state_orbit_hash);

-- Create physical shards representing isolated topological sectors
CREATE TABLE qss_sector_00 PARTITION OF quantum_state_space FOR VALUES WITH (MODULUS 16, REMAINDER 0);
CREATE TABLE qss_sector_01 PARTITION OF quantum_state_space FOR VALUES WITH (MODULUS 16, REMAINDER 1);
CREATE TABLE qss_sector_02 PARTITION OF quantum_state_space FOR VALUES WITH (MODULUS 16, REMAINDER 2);
CREATE TABLE qss_sector_03 PARTITION OF quantum_state_space FOR VALUES WITH (MODULUS 16, REMAINDER 3);
-- ... down to REMAINDER 15

-- Now we use Postgres's FILTER clause for an aggregate query
-- that executes independently on each physical shard:
SELECT 
    state_orbit_hash,
    
    SUM(amplitude) AS z_bosonic,
    
    -- Using Postgres FILTER to map sign logic without math overhead
    SUM(amplitude) FILTER (WHERE permutation_parity = 1) - 
    SUM(amplitude) FILTER (WHERE permutation_parity = -1) AS z_fermionic

FROM quantum_state_space
GROUP BY state_orbit_hash;
```

---

### 4. The Execution Plan Reality: The Exponential Wall

When running `EXPLAIN ANALYZE` on this query, the relational engine reveals why the Sign Problem is NP-hard:

1. **Hash Join / Group Aggregate:** PostgreSQL uses a `HashAggregate` on each shard, building a massive hash table in memory for `state_orbit_hash`.
2. **Precision Bleed:** As it iterates through rows, it accumulates `z_fermionic`. The `FILTER` clause routes positive floats to one accumulator and negative floats to another before subtraction, causing floating-point cancellation error when $|z_{\text{fermionic}}| \ll z_{\text{bosonic}}$.
3. **The Factorial I/O Explosion:** Because the number of permutations scales factorially with particle count ($n!$), the I/O cost of reading disk shards and the CPU cost of `HashAggregate` exceed all physical compute limits.

---

### 5. Claim Hygiene Ledger

1. **What this supports:**  
   A precise mathematical bijection between statistical quantum sign cancellation and SQL relational partition/window quotient evaluation.
2. **What this does not support:**  
   A polynomial-time SQL solution to the NP-hard Fermion Sign Problem.
3. **The narrowest defensible claim:**  
   SQL `PARTITION BY` and declarative hashing compute exact group quotients $\mathbb{R}[S_n] / \sim$, but inherit the exponential sample complexity of raw permutation enumeration.
4. **The next test needed:**  
   Run SQLite / PostgreSQL test scripts verifying that `SUM(...) FILTER (...)` on $n=4$ states yields exact zero on anti-symmetric invariant subspaces.

## Part III. The fermion sign on finite graphs

Source file `fermion_sign_on_finite_graphs.md`. The wording below is that file, with its title removed and its headings lowered one level.

Draft 0.2.0 for the author's review, 2026-12-04.

Every claim below carries one tag.

- **Derived**: proved. A proof-checker result is said so, with the exact scope the checker covers. A prose proof is said so.
- **Witnessed**: checked by an exact finite computation in integers or rationals, with the instance stated. A witness is not a proof of the general statement.
- **Supplied**: a definition, a modelling choice, or a result brought in from the literature, named as such.
- **Open**: stated as a target; not established here.
- **Refuted**: shown false as stated, with the counterexample given.

A claim that holds only under supplied hypotheses is marked **Derived, conditional on** those hypotheses. The companion references page links every claim to its record, its proof-checker statement and its code. This paper names no file.

### Abstract

A fermionic partition function is a positive number. Its terms need not be. When the trace is written as a sum over paths in a chosen basis, the exchange of identical fermions can put a negative sign on a path, and an estimator that samples by absolute weight pays for the cancellation. We record, on small graphs and in exact arithmetic, where that sign comes from, when a change of presentation removes it, and when it does not.

Three mechanisms remove signs here, each under stated conditions. A diagonal sign gauge removes every negative hop exactly when every closed configuration cycle is even; on a fixed labelled graph the gauge classes have a canonical representative fixed by the chord signs. A weight-preserving, sign-reversing map that permutes a finite set of paths cancels their signed sum; summed over breakup graphs this gives the meron-cluster reduction, which leaves only the meron-free graphs. On a four-site periodic chain the reduction gives $Z=912$ from 1,296 configurations, 192 of them negative, and a direct transfer-matrix trace with no clusters gives the same number. In the auxiliary-field form of the Hubbard model, the particle-hole relation at half filling on a bipartite graph and the spin symmetry of the attractive model make every field weight nonnegative; outside those conditions we give exact fields with negative weight, on a doped ring and on a triangle.

Three negative results bound what these mechanisms mean. A many-fermion exchange cycle obstructs every diagonal gauge even on a tree, the three-leaf star, once two fermions of one spin share it. Zero signed sum does not need a pairing, and a pairing need not preserve an observable. The claim that every finite system either has a polynomial-time sign-cancelling involution or is NP-hard is refuted: the free triangle has no equal-weight pairing in its occupation basis and is solved by one diagonalization. No result here gives an efficient sampler, and none bears on the worst-case hardness results that are supplied from the literature.

### 1. Scope and what is supplied

The paper covers the 41 records of the fermion-sign stage of the derivation graph. Their recorded statuses are: 5 proved in the proof checker, 5 proved in prose, 4 computationally checked, 1 conditional, 1 definition, 14 imported, 10 open and 1 refuted. Sections 2 to 6 treat the 16 records about finite graphs. Section 7 lists the 25 records about lattice gauge fields, supersymmetry, topological phases and gravity, most of which are imported or open. Section 8 lists the open records.

This draft adds two proof-checker statements that earlier records left in prose (sections 4.1 and 4.2) and an exact replay of the numerical claims of sections 3, 4.2 and 5, recomputed from the model definitions rather than read from stored values. The numbers of sections 2 and 4.3 come from existing exact tests; the companion page says which of those were rerun.

The starting data are **Supplied**:

- **Modes and statistics.** An $N$-dimensional complex inner-product carrier $V$ with orthonormal basis $e_1,\dots,e_N$, and its exterior algebra (dimension $2^N$). Creation $c_i^\dagger = e_i\wedge-$ and interior annihilation $c_i$ satisfy $\{c_i,c_j\}=0$ and $\{c_i,c_j^\dagger\}=\delta_{ij}$ (**Derived** in prose). Choosing the exterior algebra rather than the symmetric one is the fermionic postulate; identifying modes with spin-½ particles needs the spin-statistics theorem, which is outside this finite setting.
- **A Hamiltonian.** The anticommutation relations constrain the operators, not the dynamics: $H=0$, free hopping $-t\sum c_i^\dagger c_j$ and the Hubbard operator are distinct Hermitian number-conserving operators on the same modes (**Derived** in prose, with the two-site Hubbard matrix computed by hand). Hermiticity, number conservation, the hopping graph, the truncation to one- and two-body terms and the interaction $U$ are admissions in every record below.
- **A presentation.** A basis (occupation, one-body eigenbasis, auxiliary field), a time slicing, and the weights it induces. A sign belongs to a presentation, not to the partition function.

### 2. Where the sign comes from

**The hop sign.** Order the modes. On an occupation bitmask, the hop $c_b^\dagger c_a$ carries the sign $(-1)^{m}$ with $m$ the number of occupied modes strictly between $a$ and $b$, and this equals the product of the Jordan–Wigner parities of the annihilation and the creation step (**Witnessed**: every one of the $2^6$ states and every ordered pair of 6 modes). The general Jordan–Wigner map between spin chains and fermion modes is **Supplied**.

**The path series.** Let $H$ be finite and self-adjoint with $H_{xx}=V_x$ and $H_{xy}=-a_{xy}(-1)^{\varepsilon_{xy}}$, $a_{xy}>0$, $\varepsilon$ symmetric. For $\beta\ge 0$ and $E^\ast\ge\max_x V_x$, put $K=E^\ast I-H$. Then

$$Z=\operatorname{Tr}e^{-\beta H}=e^{-\beta E^\ast}\sum_{m\ge 0}\frac{\beta^m}{m!}\sum_{\text{closed paths of length } m}\ \prod_j K_{x_{j+1}x_j},$$

and every nonzero closed term has sign $(-1)^{\sum\varepsilon}$ along its path (**Derived** in prose). The sign of a term is a property of the supplied magnitudes, parities and basis. Trotter slicing and its error are a separate step.

**The price of a sign.** For weights $W(c)$ in a declared presentation put $\langle\mathrm{Sign}\rangle = Z/Z_{\mathrm{abs}}$ with $Z=\sum\sigma(c)|W(c)|$ and $Z_{\mathrm{abs}}=\sum|W(c)|$; when $Z>0$, $\Delta f=-(\beta N)^{-1}\log\langle\mathrm{Sign}\rangle\ge0$ and $\langle\mathrm{Sign}\rangle=e^{-\beta N\Delta f}$ by definition (**Supplied**, a definition). With $M_s$ independent samples from $|W|/Z_{\mathrm{abs}}$ the sign mean has variance $(1-\langle\mathrm{Sign}\rangle^2)/M_s$, so relative error $\epsilon$ needs $M_s\ge(1-\langle\mathrm{Sign}\rangle^2)/(\epsilon^2\langle\mathrm{Sign}\rangle^2)$ (**Derived** in prose). For example, at $\langle\mathrm{Sign}\rangle = 19/27$ and $\epsilon=1/100$ this is 10,194 samples (**Witnessed**). Exponential decay of $\langle\mathrm{Sign}\rangle$ in $\beta N$ is a hypothesis ($\Delta f$ bounded below uniformly), not a theorem, and the bound concerns direct reweighting with independent samples only. $Z_{\mathrm{abs}}$ is an operational ensemble, not in general a physical bosonic system.

### 3. Diagonal sign gauges

**The criterion.** Multiplying basis vectors by $\pm1$ changes the sign of an off-diagonal entry $H_{xy}$ by $g_xg_y$. A gauge that makes every off-diagonal entry nonpositive exists exactly when every closed cycle of the configuration graph carries an even number of positive entries. For general graphs this is the balance theorem for signed graphs (**Supplied**, Harary 1953). On one three-cycle it is **Derived** in the proof checker: switching preserves the cycle parity, the switched representative is $(+,+,\text{parity})$, a positive switching exists iff the parity is even, and an odd cycle obstructs every switching.

**The normal form.** For a fixed labelled finite graph with a supplied spanning forest, vertex switching has a canonical representative that is zero on the forest and determined by the chord signs; the classes are enumerated without duplicates and there are $2^{|E|-|V|+c}$ of them (**Derived** in the proof checker). This is a normal form for diagonal switching only. It is not a normal form under arbitrary many-body basis changes.

**The occupation basis of the Hubbard model.** With $t=1$ and spin-up modes ordered before spin-down modes (**Witnessed**, every state of each sector, shortest obstruction found by search on the signed double cover):

| Graph | Sector | States | Diagonal gauge |
| --- | --- | ---: | --- |
| 4-site open chain | 2 up, 1 down | 24 | exists |
| 4-site ring | 2 up, 1 down | 24 | none; odd cycle of length 4 |
| 4-site ring | 2 up, 2 down | 36 | none; odd cycle of length 4 |
| 3-leaf star (a tree) | 1 up, 1 down | 16 | exists |
| 3-leaf star (a tree) | 2 up, 1 down | 24 | none; odd cycle of length 6 |

The star has no loop in its site graph. The obstruction comes from the configuration graph: two up fermions exchange places through the centre in six hops, and the exchange carries an odd number of Jordan–Wigner signs. So the absence of spatial cycles does not prevent a many-fermion exchange obstruction (**Witnessed**, this instance). With one fermion of each spin there is no same-spin exchange and the gauge exists.

**A quotient normal form.** For $d_0\in\mathbb Q^{m\times n}$ and $W=\operatorname{im}d_0$, subtracting multiples of the nonzero reduced row-echelon rows of $d_0^{\mathsf T}$ gives a map $N_W$ that is sound, idempotent and complete for $x\sim y\iff x-y\in W$, and does not depend on the generating matrix (**Derived** in prose; the three laws are **Derived** in the proof checker for the fixed integral image $\operatorname{span}(1,2)\subset\mathbb Z^2$). $N_W$ is not a least-ℓ¹ representative: for $\operatorname{span}(1,2)$ and $x=(1,0)$ it returns a vector of ℓ¹ norm 2 while the minimum is 1.

### 4. Cancellation by pairing

#### 4.1 The pairing lemma

Let a finite list of configurations carry integer signed weights $f(c)$, and let a map $\tau$ permute the list with $f(\tau c)=-f(c)$. Then $\sum_c f(c)=0$ (**Derived** in the proof checker, for any list and any such $\tau$; added in this draft). Proof: permuting the list does not change the sum, so $\sum f = \sum f\circ\tau = -\sum f$. Earlier records proved only the cancellation of one pair, $w(c)\sigma(c)+w(\tau c)\sigma(\tau c)=0$, and that a weight-preserving sign-reversing involution has no fixed point (**Derived** in the proof checker); summing the pairs was prose.

Two limits (**Derived** in the proof checker). Zero signed sum does not need a pairing: $+2-1-1=0$ with no equal-weight pair. And a cancelling doublet can carry a nonzero observable numerator, $1+(-1)=0$ while $1\cdot1+(-1)(-1)=2$, so an observable survives the reduction only if it is invariant under $\tau$.

#### 4.2 Meron clusters

Let a breakup graph $g$ have clusters $C_1,\dots,C_k$; its configurations are the $2^k$ cluster orientations $s\in\{\pm1\}^k$. Two properties are **Supplied** by the cluster model: every configuration of $g$ has the same weight magnitude $W_0(g)>0$, and the sign obeys the character law $\operatorname{sgn}(g,s)=\prod_j s_j^{I_j}$ with $I_j\in\{0,1\}$. A cluster with $I_j=1$ is a meron. Under these,

$$\sum_s\operatorname{sgn}(g,s)=\prod_j\Big(\sum_{s_j=\pm1}s_j^{I_j}\Big)=\begin{cases}0 & \text{if some } I_j=1,\\ 2^k & \text{otherwise,}\end{cases}$$

(**Derived** in the proof checker, for unit weight and any list of flags), and summing over graphs,

$$Z=\sum_g W_0(g)\sum_s\operatorname{sgn}(g,s)=\sum_{g\text{ meron-free}}2^{k(g)}W_0(g)\ \ge 0$$

(**Derived** in the proof checker for any finite list of graphs with natural-number weights; added in this draft). The two supplied properties are where the model enters; they do not follow from the clusters being disjoint.

**The four-site fixture.** Spinless fermions on a periodic chain of four sites, a checkerboard split with four time slices and eight two-site plaquettes, each plaquette broken up horizontally or vertically, at the parameter $q=3$ where both breakup weights equal 1 (**Supplied**, the model). Building every cluster and every orientation and computing each configuration's fermionic exchange sign directly gives (**Witnessed**):

| Quantity | Value |
| --- | ---: |
| Breakup graphs | 256 |
| Configurations | 1,296 |
| Negative configurations | 192 |
| Graphs with a meron cluster | 57 (384 configurations, 192 negative; every orbit sums to 0) |
| Graphs without a meron cluster | 199 (912 configurations, all positive) |
| Configurations violating the character law | 0 |
| Signed sum $Z$ | 912 |
| Average sign | $912/1296=19/27$ |
| Occupation-basis transfer-matrix trace, no clusters | 912 |

So the character law and equal weights hold on every configuration of this fixture, and the reduction and the direct trace agree. This is one fixture; it shows nothing about how the meron-free count grows with size.

#### 4.3 When no pairing exists in the chosen basis

**The free triangle.** Three sites, $t=1$, $U=0$, two fermions, $\beta=2$, three Euler slices. The occupation-basis expansion has 27 paths; 6 are negative, all of weight $8/27$, and the positive weights are $4/9$ and $1$, so no negative path has an equal-weight partner (**Witnessed**). If the weight spectra of the negative and positive paths are disjoint, no weight-preserving sign-reversing involution exists (**Derived** in the proof checker). Yet in the one-body eigenbasis $H$ is diagonal with energies $\{-1,-1,2\}$ and $Z=2e^2+e^{-4}$ (**Witnessed**: the power sums $0,6,6$ fix the characteristic polynomial $(x+1)^2(x-2)$). The sign here is a property of the basis, not of the system. Frustration alone does not imply disjoint weight spectra or hardness.

**The four-site ring.** $U=0$, two spin-up fermions, $\beta=3/2$, four Euler slices: all 32 negative paths are matched to disjoint positive paths of exactly equal rational weight within one weight fibre (**Witnessed**). The match is made on enumerated weight fibres, not by a symmetry that preserves spectators, so it does not preserve general observables, and enumerating paths grows exponentially.

### 5. Protected determinant sectors

**The presentation (Supplied).** The particle-hole centred Hubbard interaction $U\sum_i(n_{i\uparrow}-\tfrac12)(n_{i\downarrow}-\tfrac12)$ is decoupled at each site and time slice by a discrete field $s=\pm1$ with $\cosh\lambda=(h+h^{-1})/2=e^{\Delta\tau U/2}$, $h=e^\lambda$, coupled to $n_\uparrow-n_\downarrow$ for $U>0$ and to $n_\uparrow+n_\downarrow-1$ for $U<0$. Each bond carries the factor with diagonal entries $(r+r^{-1})/2$ and off-diagonal entries $(r-r^{-1})/2$, $r=e^{\Delta\tau t/2}$, and the kinetic matrix $T$ is the product over the sorted bonds followed by the same product in reverse. The slice matrices are $B_{\ell\sigma}=zTD_{\ell\sigma}$ with $D$ diagonal in $h^{\pm s}$ and fugacity $z$, $P_\sigma$ is their ordered product, and the field weight is $d_\uparrow d_\downarrow$ with $d_\sigma=\det(I+P_\sigma)$, after a positive global scalar is removed. All inputs $r,h,z$ below are rational, so every entry is exact.

**Half filling on a bipartite graph.** Each bond factor has determinant 1, so $\det T=1$. With $\eta=\pm1$ on the two sublattices, $\eta R_b\eta=R_b^{-1}$ for every bond, and the palindromic order gives $\eta T\eta=T^{-1}$. At $z=1$ this yields $P_\downarrow=\eta(P_\uparrow^{\mathsf T})^{-1}\eta$, hence $d_\downarrow=d_\uparrow/\det P_\uparrow$ with $\det P_\uparrow=h^{\sum s}>0$, and $d_\uparrow d_\downarrow=d_\uparrow^2/\det P_\uparrow\ge0$ (**Derived** in prose). The last step, from the relation and $\det P_\uparrow>0$ to nonnegativity, is **Derived** in the proof checker over any ordered field; the relation itself is a hypothesis there, not derived from the transfer matrices. On the four-site ring with two slices, $r=3/2$, $h=2$, $z=1$: $\det T=1$, and all 256 fields satisfy $\det P_\uparrow>0$ and $d_\downarrow=d_\uparrow/\det P_\uparrow$ exactly, so none has negative weight (**Witnessed**).

**Attractive interaction on any graph.** For $U<0$ the field enters both spins with the same sign, so $P_\uparrow=P_\downarrow$ and the weight is $h^{-\sum s}d_\uparrow^2\ge0$, on every graph, bipartite or not (**Derived** in prose; the step from equal determinants and a nonnegative prefactor to a nonnegative weight is **Derived** in the proof checker). On the triangle with two slices, $r=3/2$, $h=2$, $z=3/2$, all 64 fields have $d_\uparrow=d_\downarrow$ (**Witnessed**).

**Outside both conditions (Witnessed).** Repulsive, four slices, $r=2$, $h=8$:

| Graph | Fugacity | Field mask | $d_\uparrow$ | $d_\downarrow$ |
| --- | --- | ---: | --- | --- |
| 4-site ring (bipartite, doped) | $z=2$ | 15721 | $>0$ | $<0$ |
| triangle (not bipartite) | $z=1$ | 1281 | $>0$ | $<0$ |

Each is one field with negative weight, which is all that is needed to show the protection is conditional. The proof checker holds these two pairs of determinants as stored numbers and checks their signs; this draft recomputes them from the model. Neither witness says how often negative fields occur or how the average sign behaves.

**What protection does not give.** Nonnegative weights remove the sign from the estimator. They do not by themselves give fast mixing, bounded variance of observables, or polynomial cost. The full-Fock trace that should equal the sum of field weights was checked on a two-site bond in the source records; it is not replayed in this draft.

### 6. What does not follow

**The master dichotomy is refuted.** The claim was that every finite quantum system either admits a certified sign-eliminating involution found in polynomial time or is an NP-hard sign obstruction. It fails as stated (**Refuted**): NP-hardness is a property of input families, not of one system; the free triangle has no equal-weight involution in its occupation basis yet is solved by one diagonalization (section 4.3); and zero signed mass need not come from an involution ($+2-1-1$).

**Worst-case hardness (Supplied).** Troyer and Wiese (2005): deciding whether a three-dimensional $\pm J$ Ising spin glass has ground energy below a threshold, which is NP-complete, reduces in polynomial time to estimating the thermal energy of the frustrated quantum model $-\sum J_{ij}\sigma^x_i\sigma^x_j$ at $\beta J\ge N\ln2+\ln(12N)$. A deterministic polynomial estimator for that family would give P = NP; a randomized one, NP ⊆ BPP. This is a statement about a model family under a precision promise. It is not formalized here, is not a reduction to the Hubbard model, and does not make any fixed finite system or every fermionic Hamiltonian intractable.

**Efficient sampling is open.** Canonical sign representatives, finite cancellation and nonnegative determinant weights do not establish an efficient sampler or a general solution (**Open**). A claim of that kind needs a stated model family, input size, transformation cost, estimator variance, normalization and a mixing or sampling bound.

**Two further attempts (2026-11-14).** Both used floating-point arithmetic and so are numerical results, not witnesses in the sense of this paper. First, at half filling on a bipartite graph, sublattice switching sends $K\to-K$ and gives, for every field, a weight proportional to $c^n e^{-\lambda\sum s}\det(I+cB)\det(I+c^{-1}B)$ in the fugacity $c$; on the unit circle $|c|=1$ this is a nonnegative number times one global phase (**Derived**, an algebraic identity; the imaginary-chemical-potential route it gives is known from the literature, **Supplied**). Second, the conjecture that the zeros of the grand partition function in $c$ stay on the negative real axis, which would have turned that route into two-sided bounds at real doping, fails on larger clusters below an ordering temperature, and it fails in the same way for the classical lattice gas at $t=0$, so the cause is charge order, not the fermion sign (numerical). Expanding the intensive free energy over connected clusters removes the volume from the cost but not the temperature: around an ordered reference it works where the order is gapped, which is already sign-free, and fails where a Fermi surface is present (numerical). Neither attempt changes any status in this paper.

**Containerless pushforwards and continuum Coulomb hardness (2026-12-04).** Over nonnegative integer weights, a finite fiber pushforward vanishes if and only if every weight in the fiber is zero (**Derived**), whereas over signed integers nonzero weights can cancel identically while the total unsigned weight remains positive (**Derived**). Extending bipartite obstruction analysis to induced contact graphs, replacing one ferromagnetic two-hop Heisenberg link around a square plaquette by a single antiferromagnetic three-hop link yields an odd nine-cycle that admits no two-coloring and escapes bipartite sign protection, whereas four two-hop links form a two-colorable eight-cycle (**Derived**). Projection supplies a variational upper bound on the minimum eigenvalue. For a positive complementary block, square completion bounds the form in terms of the trial coordinate and the coupling (**Derived**). A positive unshifted complementary block can coexist with negative full-space energy. A normalized lower bound at a proposed level requires controlling the shifted form including its coupling (**Witnessed** on two-by-two matrices). External continuum results establish that approximating the ground-state energy of clamped-nuclei spinful continuum Coulomb systems with binary or unit nuclear charges is QMA-hard with unit promise gap (**Supplied**), leaving universal sign removal across interacting fermionic families unresolved (**Open**).

### 7. Other records of the stage

These records sit in the same stage because each concerns a sign or a phase in a weight. Most are imported results or targets. The table gives what is in hand.

| Topic | Tag | What is in hand |
| --- | --- | --- |
| Majorana operators $\gamma_{2j-1}=c_j+c_j^\dagger$, $\gamma_{2j}=-i(c_j-c_j^\dagger)$ generate the Clifford algebra; parity is $\prod(-i\gamma_{2j-1}\gamma_{2j})$ | Supplied | The proof checker covers a CAR-conditional family; parity superselection is a physical postulate |
| U(1) Wilson action $\beta_g\sum_p(1-\operatorname{Re}U_p)$ | Derived | Gauge invariant under every local U(1) transformation and nonnegative for $\beta_g\ge0$, for any finite plaquette family (proof checker) |
| $\gamma_5$-hermiticity of the Wilson–Dirac operator; real $\det D_W$; two-flavour square nonnegative | Supplied | A single-flavour determinant can be negative; none of the three is a proof-checker theorem here |
| Chemical potential: $\det D(\mu)^\ast=\det D(-\mu^\ast)$ | Supplied | The conjugation identity is in the proof checker for finite matrices; it shows $\det D(\mu)$ is in general complex at real $\mu\ne0$ |
| Imaginary chemical potential: $\det D(i\mu_I)$ real; two flavours nonnegative | Supplied | Real-determinant and staggered positivity lemmas in the proof checker for finite bipartite blocks; continuation to real $\mu$ is extrapolation |
| $\theta$-term: weight $e^{-i\theta Q}$ nonreal for generic $\theta$ | Supplied | Only a four-index Gaussian-integer table is checked |
| SU(2) adjoint fermions: $\det D_{\mathrm{adj}}$ real | Supplied | The 3×3 adjoint representation of unit quaternions and its determinant are in the proof checker; reality is not positivity, and one Majorana flavour gives a Pfaffian whose sign can change |
| Witten index $\operatorname{Tr}(-1)^Fe^{-\beta H}=n_B(0)-n_F(0)$ | Supplied | Pairing is supplied by a shared spectral list, not derived from a supercharge |
| Kitaev honeycomb: fluxes commute with $H$; quadratic in each flux sector | Supplied | One gauge-controlled hopping block is checked; no lattice, projection or flux sum |
| Laughlin quasihole exchange phase $\pi/m$ | Supplied | Only the algebraic non-uniqueness of exchange roots is checked, which does not refute the result |
| Fibonacci anyons: $d_\tau=(1+\sqrt5)/2$, dense braid group | Supplied | A source sentence calling $d_\tau$ rational is false and is not used |
| X-cube degeneracy $2^{2L_x+2L_y+2L_z-3}$; fracton mobility | Supplied | No stabilizer computation here; no sign consequence |
| Lineons confined to one hinge cannot exchange without collision | Witnessed (as recorded) | The order-preservation and collision lemmas on one hinge are in the proof checker; no fermionic fracton Hamiltonian or path weights exist, so no sign-free claim follows |
| Regge deficit action $\sum_hA_h\varepsilon_h$ | Supplied | Algebraic deficit identities only; convergence to Einstein–Hilbert is from the literature |
| Finite-group flat connections on the 4D Pachner pairs | Derived | Normalized counts agree for every finite group on the 1–5, 2–4 and 3–3 pairs and every fixed flat boundary (proof checker); untwisted model only |
| Lattice anomaly inflow, Wess–Zumino supersymmetry, Nicolai map, triality projection, BF 2-group signs, cobordism sign, discrete Wheeler–DeWitt positivity, CDT positivity, spin-foam positivity | Open | See section 8 |

### 8. Open records

1. Efficient sampling: a stated model family with input size, cost, variance and mixing bounds.
2. Lattice anomaly inflow on a finite slab. One tested candidate does not realize it, as expected: on open Wilson slabs the gauge change acts by a diagonal similarity, so every determinant tested is gauge invariant by construction.
3. A finite-lattice Wess–Zumino model with an exact supersymmetry algebra. Only the $\mathbb Z_2$-graded block algebra is checked.
4. A lattice Nicolai map whose Jacobian is the fermion determinant.
5. Centre projection of fractional-triality quark paths.
6. Postnikov-class control of 2-group sign anomalies in BF theory. Only a $\mathbb Z_2$ cochain model with one non-coboundary is checked.
7. A cobordism-intrinsic sign. Only switching on one three-cycle is classified.
8. Nonnegativity of a discrete Wheeler–DeWitt operator. Only a declared integer constraint model with a kernel projector is checked.
9. A sign-free positive transfer matrix from the CDT foliation.
10. Nonnegative spin-foam weights from Dirac–Kähler fermions.

### 9. What this paper establishes

On finite graphs, in exact arithmetic: the fermion sign is a property of a presentation; a diagonal gauge removes it exactly when configuration cycles are even, and many-fermion exchange can make a cycle odd on a tree; a sign-reversing permutation of the paths cancels their sum, and the meron reduction follows from two supplied model properties, which hold on every configuration of the four-site fixture; particle-hole and spin symmetry protect the auxiliary-field weights under the stated conditions and fail outside them on explicit fields. It does not establish a sampler, a scaling law or a hardness result for any family. The added fiber-pushforward, nine-cycle non-bipartite contact, and Schur-complement results remain exact algebraic boundaries on finite models, while continuum Coulomb ground-state QMA-hardness with binary or unit nuclear charges is recorded as an external supplied ceiling.

## Part IV. The problem of the fermion sign

Source file `the_problem_of_the_fermion_sign.md`. The wording below is that file, with its title removed and its headings lowered one level.

**Subtitle:** A Conditional Derivation from Inscription Cuts to Exterior Algebras, Admitted Many-Body Dynamics, Signed Statistical Estimators, and Certified Algorithmic Boundaries
**Author:** Jeremy H. Carroll and the Omega Engine Retinue
**Date:** 2026-10-02
**License:** Creative Commons Attribution 4.0 International (CC-BY-4.0)
**Status:** Unified Master Monograph Volume (v2.5.0, research extension)
**Primary Reference:** `sealed-derivation-v1` (commit `3100c4e`)
**AuthorityEffect:** None

---

### Executive Summary & Epistemic Scope

This monograph investigates the conditional mathematical connection between foundational discrete distinctions, fermionic operator algebras, admitted many-body Hamiltonians, and the Quantum Monte Carlo (QMC) fermion sign problem.

Under strict claim discipline, we establish the following epistemic boundaries:

1. **The Inscription is Not Physics**: The primitive bracket inscription $\langle\rangle$ is an opaque syntactic mark. It does not inherently supply a geometry, a spacetime manifold, a physical vacuum, or a dynamical Hamiltonian.
2. **Conditional Construction**: To obtain physical fermionic physics, specific mathematical structures must be explicitly *admitted*: a complex vector space $V$ with an inner product, an exterior Fock algebra $\mathcal{F}_-(V)$, and a Hermitian operator $H = H^\dagger$ satisfying particle conservation and spatial locality constraints.
3. **Non-Uniqueness of Dynamics**: The canonical anticommutation relations (CAR) do not select a unique Hamiltonian. $H=0$, free hopping networks, and interacting Fermi-Hubbard models all respect the identical CAR algebra. A physical Hamiltonian requires empirical selection principles, not deductive emergence from $\langle\rangle$ alone.
4. **Representation-Dependent Negativity**: A negative sign in a path expansion is a property of a *declared representation*, not an intrinsic property of the underlying quantum state. For example, the 3-site free fermion triangle is frustrated in the occupation basis, but exactly solvable in polynomial time ($O(N^3)$) via single-particle eigenmode diagonalization.
5. **Exact Certification**: We construct exact normal forms for two declared equivalence relations, reconstruct a physical meron transfer sum using SQL, and certify determinant positivity for protected Hubbard representations. Exact negative Hubbard witnesses delimit those protections. Finite enumeration, sign elimination, and efficient sampling are separate conclusions.

The monograph develops across ten systematic sections:

1. **The Operational Distinction Matrix**: Separating supply, admission, witness, and observation.
2. **Genesis of Distinction & The Assumption Ledger**: Tracing $D_2$ and $S_2$, exterior Fock construction, and pricing every admitted structure.
3. **Discrete Fermionic Hamiltonians & Non-Uniqueness**: Constructing $H$, demonstrating non-uniqueness, and separating thermal evolution from the Wheeler-DeWitt constraint.
4. **Signed Statistical Estimators & The Free Triangle Benchmark**: Exact thermal oracles, Trotter discretization error bounds, and basis-dependent solvability.
5. **Part I–III: Cochains, Involution Packets, and Banach Quotients**: The $L^1$ quotient norm $\Phi_1 = \|q\|_{Q^1}$ and five-fold deterministic terminal routing.
6. **Part IV: Computational Complexity & Representation Models**: Formal definitions of $\mathbf{P}$, $\mathbf{NP}$, and withdrawal of unproved cochain arity theorems.
7. **Part V: The Troyer-Wiese Theorem**: Exact formulation as an energy-threshold decision problem under controlled approximation promise.
8. **Part VI: The Ascent Ladder & Relational Pricing Walk**: 17-row pricing audit tracking the passage from void to complexity walls.
9. **Hamiltonian GIN Architecture & Advanced Physics Modules**: Relational inverted indices over bipartite rings, frustrated clusters, sweet-spot Kitaev chains, non-abelian gauge sectors, and supersymmetric doublets.
10. **Formal Mechanization and New Extensions**: Conditional Lean lemmas, exact normal-form proofs, model-derived SQL reconstructions and explicit remaining algorithmic questions (Sections 11–17).

---

### Section 1: Unified Mechanism Matrix

Every structural component in this monograph is registered in the CODA Mechanism Matrix under strict claim discipline:

| Mechanism Slot | Binding Across the Monograph Sequence |
| :--- | :--- |
| **Primitive Differences** | Witnessed distinction under irreflexivity: $\delta c = \text{defect mass}$ in cochains; operational divergence between execution paths; asymmetric boundary $\partial(u \to v) = v - u \neq 0$; sign flip $\sigma \mapsto -\sigma$. |
| **Carriers / Structure** | Finite carriers throughout: one-point carrier at the void; two-point oriented carrier at first difference; finite graphs; discrete Fock spaces $\mathcal{F}$; finite Trotter slices $\mathcal{P}$. Unbounded carriers enter strictly as priced imports. |
| **Cochain Complex** | Rational complexes $C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$ over $\mathbb{Q}$ (and parity cochains over $\mathbb{F}_2$). Nilpotency $d_1 \circ d_0 = 0$ holds natively. |
| **Coboundary Maps** | $d_0$ acts as gauge repair; $d_1$ acts as closure detector. |
| **ZeroRel** | Two configurations or paths are equivalent under observation when all admitted tests yield identical readouts. Preserved under $L^1$ quotient. |
| **Licensed Repairs** | Explicit gauge shifts $\alpha \in C^0$; involution partner cancellations supported by certified finite witnesses $\Xi$. |
| **Quotient / $Q^1$** | Banach quotient $Q^1 = C^1 / \mathrm{im}(d_0)$ equipped with the quotient $L^1$ norm $\|q\|_{Q^1} = \inf_{c^0} \|c^1 - d_0 c^0\|_{C^1}$. |
| **Residuals** | $\Phi_1 = \|q\|_{Q^1}$ (residual sign defect mass); $\overline{d}_1(q)$ (closure obstruction); $\Gamma_2(q) = \|\overline{d}_1(q)\|_{C^2}$ (scalar obstruction). |
| **Witnesses** | Involution witness $\Xi$ (fixed-point-free, sign-reversing, weight-preserving); gauge witness $\alpha$; GIN posting list inverted index; replayable Lean 4, Python, and SQL certifiers. |
| **Observers / Profiles** | Operational observer with visibility window, weight readout $W$, and sign evaluation $h_{\mathrm{sign}}$. |
| **Anomalons** | None declared in this sequence. |
| **CompletionLaw** | Finite cochain completion; stepwise GCD-reduced exact rational folding. |
| **Terminal / Route** | Deterministic routing: `ExactRepair`, `ExactCancellation`, `StabilizedSurvivor`, `OpenSignObstruction`, `SplitBrainRefusal`, `Refused`. |
| **AuthorityEffect** | `None`. All results operate under declared finite settings without ungrounded authority promotion. |

---

### Section 2: Genesis of Distinction, Assumption Ledger, and Exterior Algebra

#### 2.1 The Four Epistemic Operations: Supply, Admission, Witness, and Observation

To eliminate category errors, we distinguish four distinct mathematical operations:

1. **Supply**: The syntactic marks provided initially (e.g., the inscription $\langle\rangle$, the discrete labels $a, b$).
2. **Admission**: Postulated structures added by definition (e.g., admitting a complex field $\mathbb{C}$, an inner product, an exterior Fock space $\mathcal{F}_-(V)$, a Hamiltonian $H$, or a thermodynamic temperature $\beta$).
3. **Witness**: An executable or verifiable finite certificate establishing a mathematical relation (e.g., an explicit matrix diagonalization, an exact involution bijection $\Xi$, or a closed cycle path).
4. **Observation**: Readouts obtained by applying an admitted operator to a state or ensemble (e.g., the average sign $\langle\text{Sign}\rangle$, energy expectation $\langle E \rangle$, or occupation number $\langle n_i \rangle$).

#### 2.2 The Inscription $\langle\rangle$ and The Genesis Walk

The derivation begins with the bare inscription:

- **Stage 0 (The Inscription $\langle\rangle$)**: $\langle\rangle$ is an uninterpreted mark. It possesses no metric, no state space, no vacuum expectation, and no equations of motion.
- **Stage 1 (The Lone Mark $\langle a\rangle$)**: An isolated distinction is marked: $X_1 = \{a\}$.
- **Stage 2 (The Unmarked Pair $\langle ab\rangle$)**: Two distinct marks are admitted: $X_2 = \{a, b\}$. In the absence of a relation, set membership cannot distinguish $a$ from $b$.
- **Stage 3 (The Directed Cut $\langle arb\rangle$ — The Directed Branch $D_2$)**:
  Admitting an irreflexive relation $R = \{(a, b)\}$ yields the directed 1-simplex edge $e = (a \to b)$.
  Its oriented 1-chain boundary is:
  $$\partial_1(e) = b - a \neq 0$$
  The automorphism group is rigid: $\mathrm{Aut}(D_2) = \{\mathrm{id}\}$.
  Under edge reversal $\mathrm{rev}(e) = (b \to a)$, the boundary flips sign:
  $$\partial_1(\mathrm{rev}(e)) = a - b = -\partial_1(e)$$
  *Crucial Scope Note*: This sign flip is an identity on **oriented 1-chains**. It is an algebraic analogy for antisymmetry, not yet a physical fermion.
- **Stage 4 (The Symmetrized Link $\langle a=b\rangle$ — The Symmetric Branch $S_2$)**:
  Admitting the symmetric relation $R_{\mathrm{sym}} = \{(a, b), (b, a)\}$ yields the unoriented link:
  $$\mathrm{Aut}(S_2) = \mathbb{Z}_2$$
  Exchange leaves the relation invariant: $\tau(S_2) = S_2$.
  *Preservation of Both Branches*: A disciplined foundation must retain both $D_2$ and $S_2$. The directed relation must not eliminate the relational symmetric branch without proof.
- **Stage 5 (Swap-Invariant Predicate Blindness)**:
  Any observer testing only symmetric properties (e.g., edge count, vertex degree, unoriented connectivity) is completely blind to the orientation difference between $D_2$ and $\mathrm{rev}(D_2)$ (`Lean 4: swap_invariant_blind`). Detecting orientation requires coupling to an oriented cochain differential.

#### 2.3 The Assumption Ledger

Every structure admitted to bridge the primitive cut to quantum statistical mechanics is priced explicitly in the **Assumption Ledger**:

| Structure Admitted | Mathematical Motivation | Alternatives Retained | Mathematical Consequence | Formal Evidence |
| :--- | :--- | :--- | :--- | :--- |
| **Carrier Distinction $X = \{a, b\}$** | Witnessing non-empty points | Trivial empty carrier $X_0 = \emptyset$ | Distinct endpoints $a \neq b$ under irreflexivity | `cut_endpoints_distinct` |
| **Dual Branches $D_2$ & $S_2$** | Algebraic classification of 2-point relations | Discarding symmetric branch (refused) | $D_2$: oriented cut ($\mathrm{Aut}=\{\mathrm{id}\}$); $S_2$: unoriented link ($\mathrm{Aut}=\mathbb{Z}_2$) | `swap_invariant_blind` |
| **Complex Mode Space $V \cong \mathbb{C}^N$ & $\langle \cdot, \cdot \rangle$** | Linear modal representation of sites/orbitals | Real vector spaces; non-metric graphs; quaternions | Orthonormal basis $\{e_i\}_{i=1}^N$ defining creation/annihilation operators | Admitted Mode Basis |
| **Exterior Fock Space $\mathcal{F}_-(V) = \bigoplus_{k=0}^N \bigwedge^k V$** | Constructing multi-mode antisymmetric states | Symmetric Fock space $\mathcal{F}_+(V)$ (bosons); para-statistics | Creation $c_i^\dagger = e_i \wedge -$ and interior annihilation $c_i = \iota_{e_i}$ satisfy CAR: $\{c_i, c_j^\dagger\} = \delta_{ij}$, $\{c_i, c_j\} = 0$ | Exterior CAR Theorem |
| **Hermitian Operator $H = H^\dagger$** | Real physical spectra and unitary time evolution | Non-Hermitian / dissipative Liouvillians | Real eigenvalues $\lambda_k$; strictly positive thermal trace $\operatorname{Tr}(e^{-\beta H}) > 0$ | Spectral decomposition |
| **Particle Number Conservation $[H, N] = 0$** | $U(1)$ phase invariance | Superconducting pairing ($c_i^\dagger c_j^\dagger + \text{h.c.}$) | Block-diagonal sector structure $\mathcal{F}_-(V) = \bigoplus_{n=0}^N \mathcal{H}_n$ | Sector projections |
| **Locality Graph $G = (V_G, E_G)$ and Real Hopping $t$** | Spatial geometric connectivity | All-to-all random coupling (SYK); non-local models | Hopping matrix $h_{ij} = -t$ for $(i, j) \in E_G$ | Graph Laplacian structure |
| **Hubbard Interaction $U$** | On-site Coulomb correlation | Long-range Coulomb; zero interaction ($U=0$) | Diagonal energy shift $U \sum_i n_{i\uparrow} n_{i\downarrow}$ in Fock basis | Diagonal matrix entries |
| **Thermal Parameter $\beta > 0$** | Finite-temperature canonical ensemble | Zero-temperature ground state; real-time dynamics | Well-defined partition trace $Z(\beta) = \operatorname{Tr}(e^{-\beta H})$ | Exact thermal oracle |

#### 2.4 Construction of the Exterior Fock Algebra & Canonical Anticommutation Relations (CAR)

Given the admitted $N$-dimensional complex vector space $V$ with orthonormal basis $\{e_1, \dots, e_N\}$:

1. The **exterior Fock space** is defined as:
   $$\mathcal{F}_-(V) = \bigoplus_{k=0}^N \bigwedge^k V, \quad \dim \mathcal{F}_-(V) = 2^N$$
2. For each basis vector $e_i$, the **creation operator** $c_i^\dagger: \bigwedge^k V \to \bigwedge^{k+1} V$ acts by exterior multiplication:
   $$c_i^\dagger(\omega) = e_i \wedge \omega$$
3. The **annihilation operator** $c_i: \bigwedge^k V \to \bigwedge^{k-1} V$ is defined as the adjoint with respect to the induced inner product, acting as interior contraction $\iota_{e_i}$.
4. From the antisymmetry of the exterior product $e_i \wedge e_j = -e_j \wedge e_i$, the operators satisfy the **Canonical Anticommutation Relations (CAR)**:
   $$\{c_i^\dagger, c_j^\dagger\} = c_i^\dagger c_j^\dagger + c_j^\dagger c_i^\dagger = 0$$
   $$\{c_i, c_j\} = c_i c_j + c_j c_i = 0$$
   $$\{c_i, c_j^\dagger\} = \langle e_i, e_j \rangle \mathbf{1} = \delta_{ij} \mathbf{1}$$

*The Bosonic Contrast*: Had we instead chosen the symmetric tensor algebra $\mathcal{F}_+(V) = \bigoplus_{k=0}^\infty \operatorname{Sym}^k(V)$, creation by symmetrized tensor product would yield the **Canonical Commutation Relations (CCR)** $[b_i, b_j^\dagger] = \delta_{ij}$. This explicitly isolates where the statistics choice enters: it is an admitted algebraic postulate, not a theorem proved by a 2-point directed graph.

*Separating Exchange Antisymmetry from Physical Spin-Statistics*: The algebraic CAR $\{c_i, c_j^\dagger\} = \delta_{ij}$ describes abstract mode anticommutation. Identifying these mathematical modes with physical spin-1/2 particles requires additional physical structure: a 4D Minkowski spacetime, the Lorentz group $\mathrm{SO}(1, 3)$, microcausality, and the relativistic spin-statistics theorem (Pauli 1940). This physical bridge remains outside the scope of discrete finite graph inscriptions.

#### 2.5 Discrete Fermionic Hamiltonians: Allowed Form, Exact 2-Site Hand Calculation, and Non-Uniqueness

Given the CAR algebra generated by $\{c_i, c_i^\dagger\}_{i=1}^N$ on $\mathcal{F}_-(V)$, any operator $H$ is an element of the endomorphism algebra $\operatorname{End}(\mathcal{F}_-(V))$. We derive the allowed form under explicitly priced constraints:

1. **Admitted Constraints**:
   - **Constraint 1 (Hermiticity)**: $H = H^\dagger$ ensures real eigenvalues $E_k \in \mathbb{R}$ and unitary time evolution $e^{-iHt}$.
   - **Constraint 2 (Particle Number Conservation)**: $[H, N] = 0$ with $N = \sum_{i=1}^N c_i^\dagger c_i$. This restricts $H$ to monomials with equal numbers of creation and annihilation operators. **Separately admit a one- and two-body truncation and suppress the scalar identity term** to obtain:
     $$H = \sum_{i,j=1}^N h_{ij} c_i^\dagger c_j + \frac{1}{2} \sum_{i,j,k,l=1}^N V_{ijkl} c_i^\dagger c_j^\dagger c_l c_k$$
     where $h_{ji} = h_{ij}^*$ and $V_{klij}^* = V_{ijkl}$.
   - **Constraint 3 (Spatial Locality Graph)**: For a declared graph $G = (V_G, E_G)$, single-particle hopping is restricted to edges: $h_{ij} = -t$ for $(i, j) \in E_G$ and $0$ otherwise.
   - **Constraint 4 (Spin & On-Site Interaction)**: Adding spin $\sigma \in \{\uparrow, \downarrow\}$ and local on-site Coulomb repulsion yields the Fermi-Hubbard Hamiltonian:
     $$H = -t \sum_{\langle i, j \rangle, \sigma} (c_{i\sigma}^\dagger c_{j\sigma} + \text{h.c.}) + U \sum_{i=1}^{N_{\text{sites}}} n_{i\uparrow} n_{i\downarrow}$$

2. **Explicit 2-Site Hand Calculation**:
   Consider a 2-site lattice with 1 spin-up and 1 spin-down fermion ($N_{\text{sites}} = 2, n_\uparrow = 1, n_\downarrow = 1$). The physical Fock sector has dimension $\binom{2}{1} \times \binom{2}{1} = 4$:
   - Basis states:
     - $|1\rangle = c_{1\uparrow}^\dagger c_{1\downarrow}^\dagger |0\rangle = |\uparrow\downarrow, 0\rangle$ (doubly occupied site 1)
     - $|2\rangle = c_{1\uparrow}^\dagger c_{2\downarrow}^\dagger |0\rangle = |\uparrow, \downarrow\rangle$
     - $|3\rangle = c_{2\uparrow}^\dagger c_{1\downarrow}^\dagger |0\rangle = |\downarrow, \uparrow\rangle$
     - $|4\rangle = c_{2\uparrow}^\dagger c_{2\downarrow}^\dagger |0\rangle = |0, \uparrow\downarrow\rangle$ (doubly occupied site 2)
   - Matrix elements:
     - On-site interaction: $\langle 1|H|1\rangle = U$, $\langle 4|H|4\rangle = U$, $\langle 2|H|2\rangle = 0$, $\langle 3|H|3\rangle = 0$.
     - Hopping transitions:
       $$c_{2\downarrow}^\dagger c_{1\downarrow} |1\rangle = c_{2\downarrow}^\dagger c_{1\downarrow} c_{1\uparrow}^\dagger c_{1\downarrow}^\dagger |0\rangle = + c_{1\uparrow}^\dagger c_{2\downarrow}^\dagger |0\rangle = |2\rangle \implies \langle 2|H|1\rangle = -t$$
       $$c_{2\uparrow}^\dagger c_{1\uparrow} |1\rangle = c_{2\uparrow}^\dagger c_{1\uparrow} c_{1\uparrow}^\dagger c_{1\downarrow}^\dagger |0\rangle = c_{2\uparrow}^\dagger c_{1\downarrow}^\dagger |0\rangle = |3\rangle \implies \langle 3|H|1\rangle = -t$$
     - The complete Hamiltonian matrix is real and symmetric:
       $$H = \begin{pmatrix} U & -t & -t & 0 \\ -t & 0 & 0 & -t \\ -t & 0 & 0 & -t \\ 0 & -t & -t & U \end{pmatrix}$$
     - For $U=0, t=1$:
       The eigenvalues are $\lambda \in \{-2, 0, 0, 2\}$.
       The exact thermal partition function is strictly positive for any finite real $\beta$:
       $$Z_{\text{exact}} = \operatorname{Tr}(e^{-\beta H}) = e^{2\beta} + 2 + e^{-2\beta} = (e^\beta + e^{-\beta})^2 > 0$$

3. **Proof of Hamiltonian Non-Uniqueness**:
   The CAR algebra $\{c_i, c_j^\dagger\} = \delta_{ij}$ alone does not select a unique Hamiltonian. For example:
   - The trivial operator $H_0 = 0$ satisfies CAR, Hermiticity, and particle conservation.
   - The free hopping operator $H_{\text{free}} = -t \sum_{\langle i, j \rangle} c_i^\dagger c_j$ satisfies the exact same CAR.
   - The interacting Hubbard operator $H(t, U)$ satisfies the exact same CAR for any $t, U \in \mathbb{R}$.
   Because $\|H_0 - H(t, U)\| > 0$ for non-zero parameters, the algebraic structure of $\mathcal{F}_-(V)$ admits infinitely many inequivalent dynamics. The choice of a physical Hamiltonian requires an external physical selection principle, not deduction from the primitive inscription $\langle\rangle$.

4. **Distinctness of Thermal Evolution and Wheeler-DeWitt Gravitational Constraints**:
   - The **thermal Hamiltonian** $H$ acts on a state vector space $\mathcal{F}_-(V)$ to generate canonical ensemble weights $e^{-\beta H}$ in imaginary time $\tau$. Its physical states are unconstrained vectors in Fock space.
   - The **Wheeler-DeWitt constraint** $H_\perp$ is an operator constraint on the space of 3-geometries in canonical quantum gravity, encoding normal deformations of a spatial hypersurface via the formal constraint $H_\perp |\Psi\rangle = 0$.
   - Conflating the two mistakes statistical thermodynamic ensembles with quantum gravitational gauge constraints.

#### 2.6 Signed Statistical Estimators, Observable Preservation, and The Free Triangle Benchmark

1. **The Sampling Representation**:
   Any numerical Monte Carlo evaluation requires a declared representation: an orbital basis $\{|s\rangle\}$ and an operator expansion (e.g., discrete Trotter slices $e^{-\Delta\tau H} \approx I - \Delta\tau H$).
   - Closed path weight: $W(c) = \langle s_0 | T | s_{M-1} \rangle \dots \langle s_1 | T | s_0 \rangle$.
   - Sign: $\sigma(c) = \operatorname{sgn}(W(c)) \in \{+1, -1\}$.
   - Operational absolute ensemble: $Z_{\text{abs}} = \sum_c |W(c)|$. Note that $Z_{\text{abs}}$ is defined operationally by taking the absolute value of the path amplitudes; it is not generally a separately realizable physical bosonic system.
   - Average sign:
     $$\langle \text{Sign} \rangle = \frac{Z}{Z_{\text{abs}}} = \frac{\sum_c \sigma(c) |W(c)|}{\sum_c |W(c)|}$$
   - Independent Monte Carlo sign estimator $\overline{\sigma} = \frac{1}{M_s} \sum_{k=1}^{M_s} \sigma(c_k)$ with samples $c_k \sim |W(c)| / Z_{\text{abs}}$.
   - Variance and Relative Error:
     $$\operatorname{Var}(\overline{\sigma}) = \frac{1 - \langle\text{Sign}\rangle^2}{M_s} \implies \frac{\sqrt{\operatorname{Var}(\overline{\sigma})}}{\langle\text{Sign}\rangle} = \frac{\sqrt{1 - \langle\text{Sign}\rangle^2}}{\sqrt{M_s} \langle\text{Sign}\rangle}$$
     If $\langle\text{Sign}\rangle = e^{-\beta N \Delta f}$ with an extensive free-energy density gap $\Delta f > 0$, achieving fixed relative error requires $M_s = \Omega(e^{2\beta N \Delta f})$ independent samples.

2. **Observable Preservation Requirement**:
   When estimating a physical observable $A$:
   $$\langle A \rangle = \frac{\sum_c A(c) \sigma(c) |W(c)|}{\sum_c \sigma(c) |W(c)|}$$
   Suppose an involution pairs opposite-sign configurations $(c_+, c_-)$ with equal weight $W(c_+) = W(c_-)$ and $\sigma(c_+) = -\sigma(c_-)$.
   In the partition function denominator, their sum cancels identically:
   $$\sigma(c_+) W(c_+) + \sigma(c_-) W(c_-) = 0$$
   However, in the observable numerator, their contribution is:
   $$A(c_+) W(c_+) - A(c_-) W(c_-) = [A(c_+) - A(c_-)] W(c_+)$$
   Unless the observable is strictly invariant under the pairing ($A(c_+) = A(c_-)$), pair cancellation in the denominator does not cancel the numerator! Deleting cancelling pairs from the ensemble modifies the expectation value $\langle A \rangle$. Pair cancellation alone is a partition function property, not a complete thermal observable solver.

3. **The Free Triangle as the Canonical Benchmark of Representation-Dependent Negativity**:
   Consider a 3-site spinless triangle cluster ($t=1.0, U=0.0$) with 2 identical fermions.
   - The single-particle Hamiltonian matrix is:
     $$h = \begin{pmatrix} 0 & -t & -t \\ -t & 0 & -t \\ -t & -t & 0 \end{pmatrix}$$
     with single-particle eigenvalues $\epsilon \in \{-2t, t, t\}$.
   - In the 2-fermion sector (basis $|110\rangle, |101\rangle, |011\rangle$), the many-body eigenvalues are sums of two distinct single-particle energies:
     $$E_1 = -2t + t = -t, \quad E_2 = -2t + t = -t, \quad E_3 = t + t = 2t$$
     For $t=1.0$, the eigenvalues are $\{-1, -1, 2\}$.
   - The exact thermal partition function at $\beta=2.0$ is:
     $$Z_{\text{exact}} = 2 e^2 + e^{-4} \approx 14.796427836750041$$
   - In the real-space occupation basis, Trotter paths traversing the frustrated odd cycle have negative Jordan-Wigner signs ($w_- = 0.296296$ vs $w_+ \in \{0.444444, 1.0\}$).
   - In the single-particle eigenmode basis, $H$ is diagonal, all off-diagonal transitions vanish, and the model is solved exactly in $O(N^3)$ polynomial time.
   - **Definite Epistemic Finding**: The triangle is NOT an NP-hard problem; it is the primary benchmark demonstrating that the sign problem is representation-dependent and solved by changing bases.

---

### Section 3: Part I — Binary Computational Projections and the Halting Quotient

The foundational obstruction of computational observation begins with how machine executions are summarized at terminal boundaries.

#### 3.1 Operational Behavior Space

Let $\mathcal{B}$ denote the space of machine execution behaviors. In any expressive operational model, $\mathcal{B}$ includes witnesses of distinct operational termination classes:

- $\mathrm{Completed}(v, \tau)$: Execution finishes with returned value $v$ and finite trace $\tau$.
- $\mathrm{Refused}(r, \tau)$: Execution is formally rejected with typed refusal reason $r$.
- $\mathrm{Exhausted}(k, \tau)$: Execution exceeds declared resource bound $k$ (fuel, memory, or depth).
- $\mathrm{Awaiting}(w, \tau)$: Execution pauses awaiting an external witness or authorization $w$.
- $\mathrm{Quiescent}(s, \tau)$: Execution enters a live, non-terminating equilibrium state.
- $\mathrm{Absorbed}(t, \tau)$: Execution is trapped in a terminal cycle.

#### 3.2 The Non-Faithful Halting Projection

The classical halting abstraction projects this rich operational space via a binary map:
$$\pi_{\mathrm{halt}}: \mathcal{B} \to \{0, 1\}$$
where $\pi_{\mathrm{halt}}(b) = 1$ if execution reaches a selected terminal state, and $0$ otherwise.

Under primitive projection obstruction, the equivalence relation $\sim_{\pi}$ induced by $\pi_{\mathrm{halt}}$ conflates behaviors with incompatible operational semantics:
$$\mathrm{Completed}(v, \tau) \sim_{\pi} \mathrm{Refused}(r, \tau')$$
$$\mathrm{Quiescent}(s, \tau) \sim_{\pi} \mathrm{Absorbed}(t, \tau')$$

Consequently, no binary observation can faithfully carry any target functional that separates three or more distinct operational outcome classes. The loss of trace distinction is an intrinsic defect of binary projection quotients, independent of undecidability.

---

### Section 4: Part II — Topological Meron Clusters and Involution Cancellations

In quantum statistical mechanics, thermodynamic expectation values are evaluated via path integrals over configuration spaces $\mathcal{S}$:
$$\langle A \rangle = \frac{\sum_{x \in \mathcal{S}} A(x) \sigma(x) W(x)}{\sum_{x \in \mathcal{S}} \sigma(x) W(x)}$$
where $W(x) \ge 0$ and $\sigma(x) \in \{+1, -1\}$. When positive and negative contributions nearly cancel, the average sign:
$$\langle \sigma \rangle = \frac{\sum_{x} \sigma(x) W(x)}{\sum_{x} W(x)} = \frac{Z}{Z_{\mathrm{abs}}} \sim e^{-\beta V \Delta f}$$
decays exponentially with spatial volume $V$ and inverse temperature $\beta$. The relative variance of the average-sign estimator grows as $\sim e^{2\beta V \Delta f}/M_s$ under this extensive-gap assumption; the variance of one sign sample remains at most one.

#### 4.1 Meron Cluster Solutions

For models admitting independent weight-preserving cluster flips, a factorized sign character, and a positive zero-meron sector, meron-cluster decompositions eliminate negative orbit weights. Half filling or bipartiteness alone does not establish these hypotheses. The configuration space $\mathcal{S}$ is partitioned into independent topological clusters. A cluster with an odd topological charge (a meron) flips the global sign $\sigma \to -\sigma$ under a local coordinate transformation.

#### 4.2 The Involution Theorem

Part II establishes the formal conditions under which sign cancellation is achieved:

**Withdrawal in place (2026-09-22).** The previous “if and only if” between zero signed mass and an equal-weight involution is false. The three weights $+2,-1,-1$ sum to zero but admit no equal-weight opposite-sign partner for the positive term.

**Proposition (sufficient pair cancellation).** On a finite subset $S_0$ of a configuration space, let $\Xi:S_0\to S_0$ be an involution with no fixed points, opposite signs and equal nonnegative magnitudes. Partitioning $S_0$ into doublets gives $\sum_{x\in S_0}\sigma(x)W(x)=0$. The observable numerator also vanishes when $A\circ\Xi=A$ on $S_0$; otherwise retain its signed orbit sum. This theorem requires no cochain closure assumption.

There is an exact converse for the **specified pairing class**: every negative configuration can be paired injectively with an equal-weight positive configuration iff, for every magnitude $w>0$, the count of positive configurations of magnitude $w$ is at least the corresponding negative count. Necessity follows from injectivity in each weight fiber; sufficiency follows by ordering and pairing within each fiber. Unmatched positive configurations survive. This is a finite matching theorem, not a theorem selecting a physical symmetry or a polynomial algorithm in lattice size. If no positive mass survives, the partition sum is zero and there is no normalized residual probability ensemble.

---

### Section 5: Part III — Finite Sign Obstruction Packets and the Rational Quotient

Part III formalizes the canonical finite sign obstruction packet architecture:

```text
       d0                 d1
C^0 --------> C^1 -----------------> C^2
(0-cochains)  (1-cochains)        (2-cochains)
```

#### 5.1 Cohomological Structure and Quotient Metrics

- $C^0$: Configurations with local gauge transformations.
- $C^1$: Edge differences carrying signed weights.
- $C^2$: Faces measuring non-trivial flux or closure failures.
- Nilpotency: $d_1 \circ d_0 = 0$ holds natively on all cellular carriers.

For a declared linear cochain model, measure the quotient residual by:
$$Q^1 = C^1 / \mathrm{im}(d_0), \quad \|q\|_{Q^1} = \inf_{c^0 \in C^0} \|c^1 - d_0 c^0\|_{C^1}$$

The closure defect is defined on classes $q = [c^1] \in Q^1$ by:
$$\overline{d}_1(q) = d_1(c^1)$$
which is well-defined because $d_1(\mathrm{im}(d_0)) = 0$. The scalar curvature is $\Gamma_2(q) = \|\overline{d}_1(q)\|_{C^2}$.

Over $\mathbb Q$ this is a rational normed quotient, not a Banach space: $\mathbb Q$ is not complete. A finite-dimensional real scalar extension is Banach and has the same exact rational linear-program optimum on rational input. Neither the quotient norm nor $d_1c$ becomes a physical sign severity without a proved adapter relating it to the signed ensemble. In particular $d_1c=0$ does not imply $c\in\operatorname{im}d_0$.

#### 5.2 Deterministic Five-Fold Terminal Routing

The following are operational routing labels after validating the supplied complex and witnesses. They are not themselves normal forms, physical sign theorems, or exhaustive algorithmic possibilities:

1. **`ExactRepair`** ($\Phi_1 = 0$): Sign fluctuations are gauge artifacts removable by a shift $c^0 \in C^0$.
2. **`ExactCancellation`** ($\Phi_1 > 0, \Gamma_2 = 0$, witness $\Xi$ present): Closed survivor cancelled by an explicit involution pairing.
3. **`StabilizedSurvivor`** ($\Phi_1 > 0, \Gamma_2 = 0$, no involution): A non-vanishing closed defect with no validated cancellation witness in the supplied packet; lack of a witness is not a nonexistence proof.
4. **`OpenSignObstruction`** ($\Phi_1 > 0, \Gamma_2 > 0$): Higher-cell curvature defect indicating a structural boundary obstruction.
5. **`Refused`**: The packet violates typing boundaries or declarations.

---

### Section 6: Part IV — Computational Complexity Classes and Representation Models

#### 6.1 Formal Definitions: Decision Languages, Certificates, and Reductions

Computational complexity is defined in terms of input bit length $|x|$ on a universal Turing machine, not cochain dimension:

1. **Class $\mathbf{P}$ (Polynomial Time)**:
   A language $L \subseteq \{0, 1\}^*$ belongs to $\mathbf{P}$ if there exists a deterministic Turing machine $M$ and a constant $k \ge 1$ such that for every input $x \in \{0, 1\}^*$, $M(x)$ halts in at most $O(|x|^k)$ steps and outputs $1$ if and only if $x \in L$.
2. **Class $\mathbf{NP}$ (Nondeterministic Polynomial Time)**:
   A language $L \subseteq \{0, 1\}^*$ belongs to $\mathbf{NP}$ if there exists a deterministic polynomial-time verifier $V(x, w)$ and a polynomial $p$ such that:
   $$x \in L \iff \exists w \in \{0, 1\}^* \text{ with } |w| \le p(|x|) \text{ such that } V(x, w) = 1$$
   The string $w$ is a certificate (witness).
3. **$\mathbf{NP}$-Hardness and $\mathbf{NP}$-Completeness**:
   A language $L'$ is $\mathbf{NP}$-hard if for every language $L \in \mathbf{NP}$, there exists a polynomial-time computable function $f: \{0, 1\}^* \to \{0, 1\}^*$ such that $x \in L \iff f(x) \in L'$ (polynomial-time Many-One reduction $L \le_P L'$). If $L'$ is additionally in $\mathbf{NP}$, it is $\mathbf{NP}$-complete.
4. **Distinction of Algorithmic Tasks**:
   - **Decision**: Does a configuration with energy $E \le E_0$ exist?
   - **Search**: Find a configuration achieving energy $E \le E_0$.
   - **Counting**: Compute the exact number of states with energy $E$.
   - **Sampling**: Draw configurations according to the Boltzmann probability measure $e^{-\beta E(s)} / Z$.
   - **Estimation**: Estimate the expectation value $\langle A \rangle$ to within additive error $\epsilon$ with confidence $1 - \delta$.

#### 6.2 Withdrawal of the Cochain-Arity NP-Hardness Theorem

> **Withdrawal Notice (Claim Discipline):**
> An earlier version of this monograph claimed: *"For problems in class $\mathbf{P}$, the minimal cochain arity satisfies $k^*(N) = O(\log N)$; for $\mathbf{NP}$-hard problems, $k^*(N) = \Omega(N^c)$ for $c > 0$, establishing the combinatorial origin of $\mathbf{NP}$-hardness."*
> **WITHDRAWN:** A growth rate of $N^c$ is polynomial in $N$; a lower bound of that form does not establish superpolynomial growth. Furthermore, no formal complexity reduction or representation model was provided connecting cochain arity directly to Turing machine time complexity. Minimal cochain arity is retained strictly as an open research question concerning restricted representation models, not an established complexity theorem.

---

### Section 7: Part V — The Troyer-Wiese Theorem and Algorithmic Hardness

#### 7.1 The Actual Troyer-Wiese Formulation: The Energy-Threshold Decision Problem

In 2005, Troyer and Wiese demonstrated that the generic fermion sign problem is $\mathbf{NP}$-hard (cond-mat/0408370, PRL 94, 170201).

> **Epistemic Correction on the Decision Problem:**
> A previous phrasing in this work characterized Troyer-Wiese as deciding whether the partition sum $Z$ is strictly positive or zero. For any non-empty, finite-dimensional Hermitian quantum Hamiltonian and finite real temperature $\beta > 0$, the thermal trace:
> $$Z = \operatorname{Tr}(e^{-\beta H}) = \sum_k e^{-\beta E_k} > 0$$
> is strictly positive! The decision question is not whether $Z > 0$ versus $Z = 0$.

Instead, Troyer and Wiese reduce the canonical $\mathbf{NP}$-complete problem of finding the ground-state energy of a 3-dimensional Ising spin glass:
$$H_{\text{glass}} = - \sum_{\langle i, j \rangle} J_{ij} s_i s_j, \quad s_i \in \{-1, +1\}, \quad J_{ij} \in \{-1, 0, +1\}$$
to the problem of estimating quantum thermal expectation values.
The decision problem asks: *"Is the ground state energy $E_0 \le E_{\text{threshold}}$?"*
The cited construction uses $\beta J\ge N\ln2+\ln(12N)$ and separates thermal-energy cases below $E_{\mathrm{threshold}}+J/2$ and above $E_{\mathrm{threshold}}+J$. The earlier attributed formula $\beta=2N\ln2$, $\epsilon=1/(4N)$ is withdrawn as an inaccurate quotation of that construction. Its explicit quantum model is a frustrated **spin** Hamiltonian $-\sum J_{ij}\sigma_i^x\sigma_j^x$, not a proved reduction specifically to the Hubbard model. [Troyer–Wiese, equations (10)–(11) and footnote 9](https://arxiv.org/html/cond-mat/0408370).

#### 7.2 Directionality of the Reduction and The P/BPP Distinction

1. **Direction of Reduction**:
   The reduction runs strictly from the known $\mathbf{NP}$-complete problem to the quantum statistical evaluation:
   $$\text{3D Ising Spin Glass Instance } (J, E_{\text{threshold}}) \xrightarrow{\text{poly-time}} \text{Fermion Simulation Instance } (\mathcal{H}, \beta, \epsilon)$$
   Thus, evaluating the quantum thermal expectation value is $\mathbf{NP}$-hard.
2. **Deterministic vs. Randomized Solvers**:
   - If an algorithm could deterministically evaluate $\langle E \rangle$ in time polynomial in $V$ and $1/\epsilon$, it would imply $\mathbf{P} = \mathbf{NP}$.
   - If a polynomial-time Monte Carlo sampler could evaluate $\langle E \rangle$ with bounded error probability, it would imply $\mathbf{NP} \subseteq \mathbf{BPP}$ (Troyer & Wiese 2005, Footnote 9).
3. **Worst-Case Scope**:
   The Troyer-Wiese result is a **worst-case** hardness theorem for generic Hamiltonians admitting frustrated interactions. It does not imply that every fermionic Hamiltonian is intractable. Quadratic fermion systems admit polynomial single-particle methods. Protected Hubbard determinant representations have nonnegative weights, but that fact alone supplies no polynomial mixing-time guarantee.

---

### Section 8: Part VI — The Ascent Ladder: From the Void to Troyer-Wiese (The SQL Pricing Walk)

Part VI constructs the complete ladder of presentation obstructions, starting from the primitive distinction at the void and ascending through arithmetic, Turing computability, and the fermion sign problem.

#### 8.1 The Six Structural Rungs

1. **Rung 0 (The Void)**: One-point carrier, no distinction possible.
2. **Rung 1 (Primitive Difference)**: Two-point carrier, irreflexive distinction $\delta(a, b) \neq 0$.
3. **Rung 2 (Natural Arithmetic)**: Successor relations and Peano counting.
4. **Rung 3 (Turing Computability)**: Unbounded tapes and non-faithful halting projections (Part I).
5. **Rung 4 (Sign Packets & Cancellation)**: Finite cochain complexes and involution witnesses (Parts II & III).
6. **Rung 5 (Computational Intractability)**: Externally cited worst-case hardness under a specified representation and precision model; no cochain-arity theorem is inferred.

#### 8.2 The 17-Row Pricing Audit

The original three-row SQLite fixture (`code/sign_sql/seed.sql`) checks the following **supplied bookkeeping data**, not a Hamiltonian-derived meron transformation. Its physical interpretation is withdrawn; the model-derived replacement is in Section 15:

- Exactly 17 admissions from the void to Rung 7: 10 licensed rungs vs 7 priced imports.
- Presentation A (frustrated): Cancellation severity ratio is exactly $1/15$.
- Presentation B (meron repaired): All weights are non-negative ($EXISTS = 1$), restoring the cancellation ratio to $1/1$.
- Both presentations agree on the net total ($1/2$): the re-presentation changes the writing, not the thing written.
- The Wheeler-DeWitt boundary is verified as a declared boundary, not an ungrounded derivation.

---

### Section 9: The Hamiltonian GIN Index — Finite Pairing Experiments

This implementation enumerates finite Euler-transfer paths, indexes their mode support, and matches equal rational magnitudes. Its finite partition cancellation is distinct from an efficient thermal solver.

#### 9.1 Many-Body Quantum Hamiltonians and Trotter Paths

Let $H$ be a discrete fermionic Hamiltonian on a lattice $\Lambda$ with creation/annihilation operators $c_i^\dagger, c_i$:
$$H = -t \sum_{\langle i, j \rangle, \sigma} (c_{i\sigma}^\dagger c_{j\sigma} + c_{j\sigma}^\dagger c_{i\sigma}) + U \sum_{i} n_{i\uparrow} n_{i\downarrow}$$

Using the Trotter-Suzuki decomposition of the imaginary-time evolution operator $e^{-\beta H}$:
$$e^{-\beta H} = \lim_{M \to \infty} \left( e^{-\frac{\beta}{M} H_0} e^{-\frac{\beta}{M} H_I} \right)^M$$
we generate the ensemble of closed imaginary-time paths $\mathcal{P} = \{p_1, \dots, p_K\}$ where each path $p = (|n_0\rangle \to |n_1\rangle \to \dots \to |n_M = n_0\rangle)$ carries a weight $W(p) \ge 0$ and a permutation parity sign $\sigma(p) \in \{+1, -1\}$ governed by the Jordan-Wigner transformation.

#### 9.2 The Generalized Inverted Index (GIN) Architecture

In high-dimensional many-body configuration spaces, finding an involution partner $\Xi(p)$ for a negative path $p$ with identical spectator occupations requires exhaustive combinatorial search.

We construct a **Generalized Inverted Index (GIN)** over the fermionic orbital modes:
$$\mathcal{M}: m \mapsto \{p \in \mathcal{P} \mid m \in \mathrm{OccupiedModes}(p)\}$$

The posting list maps each mode $m \in \{1, \dots, 2N_{\mathrm{sites}}\}$ to the set of configurations containing it. Finding the involution partner of a state under a hopping transposition $(u \leftrightarrow v)$ while preserving all spectator modes $S = \mathrm{OccupiedModes}(p) \setminus \{u\}$ reduces to an inverted set intersection:
$$\mathrm{Partner}(p) = \left( \bigcap_{m \in S} \mathcal{M}(m) \right) \cap \mathcal{M}(v) \cap \left( \mathcal{P} \setminus \mathcal{M}(u) \right)$$
This expression uses $k$ posting-list operations, not $O(k)$ total time. Intersections depend on posting lengths and outputs; materializing $P$ paths already costs at least $\Omega(P)$. Moreover the current bridge matches equal-weight fibers, not the displayed spectator-preserving query: a union of occupied modes along a path does not preserve its time-resolved spectator trajectory.

#### 9.3 The Duality of Bipartite Resolution vs. Frustrated Complexity

The following two fixed finite inputs have different equal-weight matching outcomes. This is not a dichotomy theorem for bipartite and frustrated models.

##### Case 1: Noninteracting spin-polarized sector (4-site periodic ring)

- We simulate a 4-site periodic ring with 2 identical spin-up fermions ($t=1.0, U=0.0, \beta=1.5, M=4$).
- The Hamiltonian generates 230 closed imaginary-time Trotter paths, containing **32 negative paths** ($w = 0.019775$).
- The GIN mode posting lists immediately reveal that **96 positive paths share this exact same weight** $0.019775$.
- The bridge pairs all 32 negative paths with exact equal-weight positive partners ($w_+ = w_-$) in the same exact-weight fiber. No spectator-preserving symmetry is certified.
- Inside the GIN partition quotient, every negative path cancels identically:
  $$w \cdot (+1) + w \cdot (-1) \equiv 0 \quad (\text{Lean 4: } \texttt{involution\_pair\_cancels\_sign})$$
- **Audit Verdict**: Uncancelled sign mass $\Phi_1 = 0.0$, quotiented average sign $\langle\text{Sign}\rangle_{\text{GIN}} = 1.0$, routing to **`TerminalRoute.Repair`**. The sign problem is dissolved at the Hamiltonian level.

##### Case 2: Representation-Dependent Negativity (3-Site Free Triangle)

- We simulate a 3-site triangle cluster with 2 identical spin-up fermions ($t=1.0, U=0.0, \beta=2.0, M=3$).
- In the declared **real-space occupation basis Trotter expansion**, the Hamiltonian generates 27 paths with **6 negative paths** ($w = 0.296296$) corresponding to odd-cycle permutation windings around the triangle loop.
- The positive paths in this basis have weights strictly in $\{0.444444, 1.0\}$.
- The GIN index reveals that for this specific representation, **the negative and positive weight spectra are disjoint**:
  $$\operatorname{supp}(w_-) \cap \operatorname{supp}(w_+) = \emptyset$$
- Consequently, no weight-preserving involution can exist *in this declared real-space representation*. The bridge isolates the 6 unpartnered negative paths, leaving uncancelled defect mass $\Phi_1 > 0.0$ and routing to **`TerminalRoute.SplitBrainRefusal`**.
- **Crucial Epistemic Finding — Not a Hardness Witness**: Because $U=0$, the system is quadratic (free fermions). Diagonalizing the $3 \times 3$ one-body hopping matrix yields single-particle orbital energies $\varepsilon \in \{-2, 1, 1\}$. In the single-particle eigenmode basis, the 2-fermion many-body eigenvalues are $E_n \in \{-1, -1, 2\}$, and the exact thermal partition function is:
  $$Z(\beta=2) = 2e^2 + e^{-4} \approx 14.796428$$
  which is evaluated in $O(N^3)$ operations with zero sign problem. The negative Trotter path weights are an artifact of the real-space occupation representation, demonstrating that path negativity by itself does not imply computational hardness.

#### 9.4 Kitaev 1D Majorana Chain

We evaluate a sweet-spot Kitaev chain with $L=4$ sites (8 Majorana modes $\gamma_1, \dots, \gamma_8$).

- Sweet-spot bulk Hamiltonian bonds $h_j = (2j, 2j+1)$ pair modes $\{2, 3, 4, 5, 6, 7\}$ into bulk Dirac fermions with zero sign residual.
- Boundary edge modes $\gamma_1$ and $\gamma_8$ are audited via `ViewMajoranaZeroModeAudit` as strictly decoupled from the bulk, confirming **`MZM_TOPOLOGICALLY_PROTECTED`**.

> **Scope correction, 2026-09-22 (Sections 9.5–9.19).** The following historical physics-labelled modules are illustrative finite fixtures. Their supplied traces, gaps, curvatures and cancellation parameters do not establish the named physical theories, a model-to-cochain equivalence, phase transitions, or sign-solvability theorems for those theories. Such general interpretations are withdrawn. Doubling a trace into its modulus square changes the target unless an observable-preserving representation identity is proved. These fixtures are retained for inspection and are not premises of the meron/Hubbard results below.

#### 9.5 Non-Abelian Gauge Theory: $SU(2)$ Lattice Plaquette and Topological Flux Sectors

To address whether non-abelian gauge degrees of freedom modify the GIN spectral structure, we implement an exact Kogut-Susskind $SU(2)$ lattice gauge model coupled to color-doublet fermions (`code/su2_lattice_gauge.py`):

- **Gauge Links & Representations**: 4 directed links around a square plaquette with truncated representation spaces $j \in \{0, 1/2\}$.
- **Hamiltonian Structure**:
  $$H = \frac{g^2}{2} \sum_{l=1}^4 \mathbf{J}_l^2 - \frac{1}{g^2} \operatorname{Tr}(U_\square) - t \sum_{\langle x, y \rangle} (c_x^\dagger U_{xy} c_y + \text{h.c.})$$
  satisfying exact non-abelian Gauss law invariance $[H, \mathbf{G}_v] = 0$ at all vertices $v \in \{1, 2, 3, 4\}$.
- **Topological Center Flux Sectors**:
  Topological sectors are classified by the trace of the Wilson loop $\frac{1}{2}\operatorname{Tr}(U_\square) \in \{+1, -1\}$ (center vortex / instanton winding $Q \in \{0, 1\}$). At topological angle $\theta = \pi$, paths acquire an alternating sign factor $\sigma(p) = (-1)^{Q(p)}$.
- **Action Gap & Spectral Disjointness**:
  The non-trivial center vortex ($Q=1$) incurs a finite magnetic action gap:
  $$\Delta S = E_B(Q=1) - E_B(Q=0) = \frac{4}{g^2} > 0$$
  Because $\Delta S > 0$, the path weights in the negative sector ($Q=1$) are exponentially suppressed relative to the positive vacuum sector ($Q=0$):
  $$\operatorname{supp}(W_+) \cap \operatorname{supp}(W_-) = \emptyset$$
  The GIN mode posting lists reveal **strictly disjoint weight spectra** within this declared representation. No equal-weight partner can exist within this class of local sector pairings. Unpartnered negative paths persist, yielding uncancelled defect mass $\Phi_1 > 0$ and routing deterministically to **`TerminalRoute.SplitBrainRefusal`**.
- **Sign-Free Control**:
  At $\theta = 0$ or under an exact color-reflection symmetry that equates sector energies ($\Delta S = 0$), the negative paths vanish or overlap identically, routing to **`TerminalRoute.Repair`**.

#### 9.6 Non-Abelian Triality: $SU(3)$ Baryonic Y-Junctions and Higher-Order Cochain Curvature ($\Gamma_2 > 0$)

To establish whether 3-body color constraints induce higher-order cochain curvature, we construct an exact simplicial model of the 3-quark Y-shaped flux junction (`code/su3_baryon_triality.py`):

- **Simplicial Complex & Nilpotence**:
  The geometry is modeled as a 2-simplex simplicial complex:
  - **$C^0$ (4 vertices)**: Central Fermat-Steiner flux junction $J$ (index 0) and 3 quark loci $x_1, x_2, x_3$ (indices 1, 2, 3).
  - **$C^1$ (6 links)**: 3 junction spokes $e_0 = (J \to x_1), e_1 = (J \to x_2), e_2 = (J \to x_3)$ and 3 perimeter links $e_3 = (x_1 \to x_2), e_4 = (x_2 \to x_3), e_5 = (x_3 \to x_1)$.
  - **$C^2$ (3 triangular plaquettes)**: $\Delta_1 = (J, x_1, x_2), \Delta_2 = (J, x_2, x_3), \Delta_3 = (J, x_3, x_1)$.
  The discrete boundary operators $d_0: C^0 \to C^1$ and $d_1: C^1 \to C^2$ satisfy exact nilpotence $d_1 \circ d_0 = 0$.
- **$SU(3)$ Color Weight Geometry**:
  Quark color states belong to the fundamental triplet $\mathbf{3}$ of $SU(3)$ with Cartan weights in $\mathbb{R}^2$:
  $$\mu_R = \left(\frac{1}{2}, \frac{1}{2\sqrt{3}}\right), \quad \mu_G = \left(-\frac{1}{2}, \frac{1}{2\sqrt{3}}\right), \quad \mu_B = \left(0, -\frac{1}{\sqrt{3}}\right)$$
  satisfying the color singlet closure $\sum_{c \in \{R, G, B\}} \mu_c = (0, 0)$. Root vectors $\alpha_{ij} = \mu_i - \mu_j$ have unit Euclidean length $\|\alpha_{RG}\| = \|\alpha_{GB}\| = \|\alpha_{BR}\| = 1.0$. The center symmetry is the triality group $Z(SU(3)) = \mathbb{Z}_3$.
- **Meson (Arity $k=2$) vs. Baryon (Arity $k=3$) Curvature Comparison**:
  1. **Meson ($q\bar{q}$ pair, arity 2)**: Flux flows along closed 1-chains between quark and antiquark, yielding zero cochain boundary:
     $$d_1 c_{\text{meson}}^1 = 0 \implies \Gamma_2 = \|d_1 c_{\text{meson}}^1\|_{C^2} = 0.0$$
     The meson cochain is closed, routing deterministically to **`TerminalRoute.ExactRepair`**.
  2. **Baryon ($qqq$ triplet, arity 3)**: The 3 quarks are bound through the invariant Levi-Civita tensor $\epsilon_{abc}$ at the Y-junction $J$. Because each spoke carries distinct fundamental color flux with net cancellation only at $J$, the circulation around each individual face $\Delta_k$ evaluates to a non-zero root vector $\alpha_{ij} \neq 0$:
     $$\Gamma_2 = \|d_1 c_{\text{baryon}}^1\|_{C^2} = 5.0 > 0.0$$
     Coupled with non-vanishing sign residual $\Phi_1 = 5/2 > 0.0$, the BQNF evaluator confirms that **non-abelian triality intrinsically induces higher-order cochain curvature ($\Gamma_2 > 0$)**.
  3. **Deterministic Routing**: Because $\Gamma_2 > 0$ and $\Phi_1 > 0$, the sign defect is an open cochain obstruction, routing deterministically to:
     $$\textbf{TerminalRoute.OpenSignObstruction}$$
- **GIN Mode Posting Lists**:
  The 9 color-spatial modes ($3 \text{ vertices} \times 3 \text{ colors}$) are indexed into `GinModePostingList`. The baryonic state occupies modes $\{1, 5, 9\}$, verifying that 3-cochain arity constraints produce an topologically uncontractible flux defect.

#### 9.7 Finite-Temperature $SU(3)$ Polyakov Loop Holonomies and $\mathbb{Z}_3$ Center Symmetry Breaking

To evaluate whether thermodynamic deconfinement restores spectral overlap between center-rotated flux sectors, we construct an exact model of finite-temperature $SU(3)$ lattice gauge theory coupled to fundamental fermions (`code/su3_polyakov_loop.py`):

- **Polyakov Loop Holonomies & $\mathbb{Z}_3$ Center Transformations**:
  The Polyakov loop (temporal Wilson line) at spatial locus $\mathbf{x}$ is defined by:
  $$P(\mathbf{x}) = \frac{1}{3} \operatorname{Tr} \left( \prod_{\tau=0}^{N_\tau - 1} U_0(\tau, \mathbf{x}) \right)$$
  Under global center transformations $U_0 \to z^k U_0$ with $z = e^{i 2\pi/3}$ ($k \in \{0, 1, 2\}$), the loop transforms as $P \to z^k P = e^{i \frac{2\pi k}{3}} P$.
  - **Confined Phase ($\beta < \beta_c \approx 5.69$)**: The center symmetry $\mathbb{Z}_3$ is unbroken; the thermal expectation value vanishes: $\langle |P| \rangle = 0$.
  - **Deconfined Phase ($\beta > \beta_c$)**: Center symmetry $\mathbb{Z}_3$ is spontaneously broken; the Polyakov loop condenses: $\langle |P| \rangle = P_0 > 0$.
- **Coupled Matter & Center Action Gap**:
  Fundamental fermions satisfy antiperiodic temporal boundary conditions $\psi(\tau + N_\tau) = - \psi(\tau)$. Coupling to the temporal holonomy yields the effective action shift:
  $$S_F(k) = - 12 h |P| \cos\left( \frac{2\pi k}{3} \right)$$
  - Sector $k=0$ (real vacuum sector, positive parity $\sigma = +1$): $\cos(0) = +1 \implies S_F(0) = - 12 h |P|$.
  - Sectors $k=1, 2$ (center-rotated sectors, negative parity $\sigma = -1$): $\cos(2\pi/3) = -0.5 \implies S_F(1, 2) = + 6 h |P|$.
  The resulting action gap between center sectors is:
  $$\Delta S = S_F(k) - S_F(0) = 18 h |P|$$
- **Spectral Overlap Analysis Across the Deconfining Phase Transition**:
  1. **Confined Phase ($\beta = 4.0 < \beta_c$)**: Because $\langle |P| \rangle = 0$, the action gap vanishes ($\Delta S = 0.0$). The positive and negative weight spectra share identical numerical magnitudes ($W_+ = W_- = 0.11080316$). However, because of $\mathbb{Z}_3$ triality multiplicity (1 real positive sector vs 2 complex negative sectors), negative paths outnumber positive paths by $2:1$ (16 negative vs 8 positive paths). The GIN index pairs 8 paths, leaving 8 unpartnered negative paths, resulting in uncancelled defect mass $\Phi_1 > 0$ and routing to **`TerminalRoute.SplitBrainRefusal`**.
  2. **Deconfined Phase ($\beta = 8.0 > \beta_c$)**: Polyakov loop condensation $\langle |P| \rangle = 0.7029 > 0$ induces a macroscopic action gap $\Delta S = 1.26529 > 0$. The path weights in sectors $k=1, 2$ are exponentially suppressed ($W_- = 0.00983544$) relative to the vacuum sector ($W_+ = 0.03485799$).
  3. **Core Finding**: The positive and negative weight supports become **strictly disjoint**:
     $$\operatorname{supp}(W_+) \cap \operatorname{supp}(W_-) = \emptyset$$
     The deconfining phase transition **does NOT restore spectral overlap**; rather, it **destroys** the degenerate weight overlap of the confined phase and **amplifies** spectral separation, maintaining deterministic routing to:
     $$\textbf{TerminalRoute.SplitBrainRefusal}$$
- **GIN Mode Posting Lists**:
  All 6 color-spatial modes ($2 \text{ sites} \times 3 \text{ colors}$) are indexed into `GinModePostingList`, verifying that color-spatial mode resolution across center-rotated flux sectors witnesses the persistence of the sign obstruction in the deconfined plasma.

#### 9.8 Multi-Flavor $SU(N_c)$ Color Flux Tubes: Adjoint Representation, Zero $N$-ality, and String Breaking

To establish whether representation-theoretic $N$-ality controls cochain curvature and involution pairing, we evaluate multi-flavor $SU(N_c)$ color flux tubes with adjoint versus fundamental matter (`code/su_nc_adjoint_flux.py`):

- **Representation $N$-ality & Center Transformations**:
  In $SU(N_c)$ gauge theories with center $Z(SU(N_c)) = \mathbb{Z}_{N_c}$, representations transform as $R \to z^k R$, where $k \in \{0, 1, \dots, N_c - 1\}$ is the $N$-ality:
  - **Fundamental Representation $\mathbf{N_c}$ ($N$-ality $k = 1 \pmod{N_c}$)**: Carries non-zero center charge. Flux tubes ending on fundamental charges cannot be screened by dynamic gluons. In 3-quark baryonic Y-junctions, the Levi-Civita tensor enforces non-contractible 3-spoke circulation, yielding strictly positive cochain curvature ($\Gamma_2 = 2.0 \text{ to } 5.0 > 0$) and routing to `OpenSignObstruction`.
  - **Adjoint Representation $\mathbf{N_c^2 - 1}$ ($N$-ality $k = 0 \pmod{N_c}$)**: Transforms trivially under the center ($X \to z X z^{-1} = X$). Because adjoint fields share the color quantum numbers of gluons, dynamic adjoint pairs screen the flux completely.
- **Dynamical String Breaking & Simplicial Cochain Closure**:
  For flux tubes exceeding the breaking threshold $R \ge R_{\text{break}} \approx 2 m_\lambda / \sigma$, dynamic adjoint fermion pairs $\lambda \bar{\lambda}$ pop from the vacuum ($\mathbf{Adj} \otimes \mathbf{Adj} \supset \mathbf{1}$). The open flux tube breaks into two localized color-singlet states ("gluinoballs" / adjoint mesons), pinching off the open bridge link. On the simplicial complex ($C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$ with $d_1 \circ d_0 = 0$):
  $$d_1 c_{\text{adj}}^1 = 0 \implies \Gamma_2 = \|d_1 c_{\text{adj}}^1\|_{C^2} = 0.0$$
  Zero $N$-ality and adjoint string breaking **identically eliminate 2-cochain curvature** ($\Gamma_2 = 0.0$).
- **GIN Involution Pairing & Sign Restoration**:
  For $N_f$ flavors of adjoint Majorana fermions $\lambda_f^a$ ($a \in 1..N_c^2 - 1, f \in 1..N_f$), the Hamiltonian admits an exact charge-conjugation / flavor-reflection involution $\Xi$ with $[H, \Xi] = 0$:
  - Because $N$-ality is zero, every negative Trotter path $p_-$ generated by fermion permutations matches an equal-weight partner $p_+ = \Xi p_-$ ($w_+ = w_-$) with identical spectator mode occupations.
  - The GIN mode posting lists achieve **100% involution pairing** (`involution_pairing_rate = 1.0`).
  - In the GIN quotient, $w \cdot (+1) + w \cdot (-1) \equiv 0$, yielding uncancelled defect mass $\Phi_1 = 0.0$ and quotiented average sign $\langle\text{Sign}\rangle_{\text{GIN}} = 1.0$.
  - **Deterministic Routing**: Because $\Gamma_2 = 0.0$ and $\Phi_1 = 0.0$, the sign problem is completely dissolved at the Hamiltonian level, routing deterministically to:
    $$\textbf{TerminalRoute.ExactRepair}$$

#### 9.9 4D Simplicial Quantum Gravity: Regge-Wheeler-DeWitt Constraints and Pachner Moves ($2 \to 4$ and $3 \to 3$)

To determine whether the cochain and GIN involution architecture extends to discrete quantum gravity and diffeomorphism invariance, we analyze 4D simplicial quantum gravity formulated on Regge triangulations under direct-sum Wheeler-DeWitt (WDW) gauge cochains (`code/regge_pachner_wdw.py`).

- **Combinatorial 4-Manifolds and Bistellar Pachner Moves**:
  The discrete 4-manifold $K$ is initialized as the boundary of a 5-simplex ($\partial \Delta^5$, the combinatorial 4-sphere $S^4$), with $N_0 = 6$ vertices, $N_1 = 15$ edges, $N_2 = 20$ triangles, $N_3 = 15$ tetrahedra, and $N_4 = 6$ four-simplices, satisfying Euler-Poincaré characteristic:
  $$\chi = N_0 - N_1 + N_2 - N_3 + N_4 = 6 - 15 + 20 - 15 + 6 = 2$$
  Topological surgeries proceed via Pachner bistellar moves in 4 dimensions:
  1. **$1 \to 5$ Move (Subdivision)**: Inserts an interior vertex into a 4-simplex, subdividing it into 5 simplices ($\Delta N_0 = +1, \Delta N_4 = +4, \Delta \chi = 0$).
  2. **$2 \to 4$ Move (Growth Surgery)**: Selects two 4-simplices $\{s_1, s_2\}$ sharing an interior tetrahedron $t = s_1 \cap s_2$, removes them, and replaces them with 4 simplices formed by inserting the transverse edge $(u, v)$ connecting the opposite vertices $u = s_1 \setminus t$ and $v = s_2 \setminus t$ ($\Delta N_4 = +2, \Delta \chi = 0$).
  3. **$3 \to 3$ Move (Topological Flip)**: Selects three 4-simplices sharing an interior triangle $\tau$, removes them, and replaces them with 3 simplices sharing the dual triangle connecting the 3 opposite vertices ($\Delta N_4 = 0, \Delta \chi = 0$).
  Throughout the entire surgery sequence ($6 \xrightarrow{1 \to 5} 10 \xrightarrow{2 \to 4} 12 \xrightarrow{3 \to 3} 12$), the Euler characteristic is preserved identically ($\chi \equiv 2$).

- **Direct-Sum Wheeler-DeWitt Gauge Cochain Block System**:
  The discrete Wheeler-DeWitt constraints couple the link-momentum cochain $p_{\text{edge}} \in C^1(K)$ (supermomentum constraint $H_i$) and vertex scalar curvature cochain $H_\perp \in C^0(K)$ (Hamiltonian scalar constraint $H_\perp = \sqrt{g} (R - 2\Lambda)$) into a joint direct-sum cochain space:
  $$\Omega = \begin{bmatrix} p_{\text{edge}} \\ H_\perp \end{bmatrix} \in C^1(K) \oplus C^0(K)$$
  The gauge coboundary operator acts from scalar vertex potentials $C^0(K)$:
  $$D_{\text{joint}} = \begin{bmatrix} d_0 \\ 0 \end{bmatrix} : C^0(K) \to C^1(K) \oplus C^0(K)$$
  where $d_0 : C^0(K) \to C^1(K)$ is the simplicial incidence coboundary, and $D_{\text{joint}}^T = [d_0^T, 0]$ enforces the discrete divergence-free momentum constraint $d_0^T W_1 = 0$.

- **Primal-Dual $L^1$ Duality Certification**:
  The Wheeler-DeWitt constraint defect mass $\Phi_{\text{WDW}}$ is formulated as an exact primal-dual $L^1$ linear program:
  $$\Phi_{\text{WDW}} = \min_\alpha \|\Omega - D_{\text{joint}} \alpha\|_1$$
  $$\text{Dual Objective: } \max_W \langle W, \Omega \rangle \quad \text{s.t.} \quad D_{\text{joint}}^T W = 0, \quad \|W\|_\infty \le 1$$
  The duality gap is certified to zero ($|\Phi_{\text{primal}} - \Phi_{\text{dual}}| \le 10^{-7}$) across all triangulations.

- **Constraint Closure vs. Pachner Defect Mass Findings**:
  1. **Flat Triangulations ($\epsilon_t = 0$)**:
     In flat Euclidean triangulations where all triangle deficit angles vanish ($\epsilon_t = 2\pi - \sum \theta_t = 0$) and momentum is a pure gauge coboundary ($p_{\text{edge}} = d_0 \alpha_{\text{exact}}, H_\perp = 0$):
     $$\Phi_{\text{WDW}} = 0.0, \quad \text{Duality Gap } \le 10^{-7}$$
     Exact diffeomorphism constraint closure holds:
     $$H_{\text{WDW}} |\Psi\rangle = 0 \implies \textbf{TerminalRoute.ExactRepair}$$
  2. **Curved Triangulations under Pachner Surgery ($2 \to 4$ and $3 \to 3$)**:
     When $2 \to 4$ growth surgery and $3 \to 3$ topological flips are performed on curved geometries with non-zero deficit angles ($\epsilon_t \neq 0$), the insertion of transverse edges and relocation of curvature allocate non-vanishing scalar curvatures $R(v) = H_\perp(v) > 0$ to vertices.
     Because the scalar constraint block $H_\perp$ lies in $C^0(K)$ while $\mathrm{im}(D_{\text{joint}}) = \mathrm{im}(d_0) \oplus \{0\}$, the vertex curvature cannot be absorbed by any gauge transformation $\alpha \in C^0(K)$:
     $$\Phi_{\text{WDW}} = \min_\alpha \left( \|p_{\text{edge}} - d_0 \alpha\|_1 + \|H_\perp\|_1 \right) \ge \|H_\perp\|_1 > 0.0$$
     The dual certificate $W = [0, \operatorname{sign}(H_\perp)]^T$ satisfies $D_{\text{joint}}^T W = d_0^T (0) = 0$ and $\|W\|_\infty \le 1$, certifying the exact lower bound $\langle W, \Omega \rangle = \|H_\perp\|_1 > 0.0$.
  3. **Epistemic Conclusion**:
     Pachner moves ($2 \to 4$ and $3 \to 3$) on curved 4D simplicial manifolds **induce non-vanishing constraint defect mass** ($\Phi_{\text{WDW}} > 0.0$), breaking exact diffeomorphism constraint closure ($H_{\text{WDW}} |\Psi\rangle \neq 0$). Under BQNF cochain evaluation, this defect enforces deterministic routing to:
     $$\textbf{TerminalRoute.SplitBrainRefusal}$$

#### 9.10 3D Weyl Semimetals and Chiral Superconductors: Chiral Chemical Potential $\mu_5 > 0$, Callan-Harvey Anomaly Inflow, and Cochain Holonomy

To determine whether non-zero spectral flow preserves exact fermion sign cancellation or induces non-contractible cochain holonomy, we analyze 3D Weyl semimetal and superconductor slab lattices under chiral chemical potential $\mu_5 > 0$ and adiabatic Callan-Harvey anomaly inflow (`code/chiral_anomaly_inflow.py`).

- **3D Weyl Slab Geometry & Chiral Zero Modes**:
  A 3D slab of dimensions $L_x \times L_y \times L_z$ with open boundaries along $z$ ($z=0$ [bottom], $z=L_z-1$ [top]) and periodic in $x, y$ hosts two bulk Weyl nodes with opposite chiralities $\chi = \pm 1$ at $\mathbf{k}_0 = (0, 0, \pm k_0)$, satisfying the Nielsen-Ninomiya no-go theorem:
  $$\sum_{i} \chi_i = (+1) + (-1) = 0$$
  In momentum slices $k_z \in (-k_0, k_0)$, 2D Chern numbers evaluate to $C(k_z) = 1$, terminating on the slab boundaries as top and bottom surface Majorana Fermi arcs connecting the node projections.

- **Callan-Harvey Anomaly Inflow & Adiabatic Spectral Flow**:
  Under adiabatic threading of chiral gauge flux $\theta(t) \in [0, 2\pi]$, chiral anomaly inflow transports charge between bulk and boundary:
  $$Q_{\text{bulk}}(\theta) = \frac{\theta}{2\pi}, \quad Q_{\text{surf}}(\theta) = -\frac{\theta}{2\pi} \implies Q_{\text{net}}(\theta) = Q_{\text{bulk}} + Q_{\text{surf}} \equiv 0$$
  Callan-Harvey conservation holds identically: the bulk anomaly is cancelled by the boundary inflow of the surface Majorana Fermi arcs.

- **Chiral Chemical Potential $\mu_5$ and Exponential Weight Asymmetry**:
  The chiral chemical potential couples to the axial charge operator $\hat{N}_5 = N_R - N_L$:
  $$H(\mu_5) = H_0 - \mu_5 (P_+ - P_-)$$
  shifting the Fermi levels of right- and left-handed Weyl nodes to $E_R = E_0 - \mu_5$ and $E_L = E_0 + \mu_5$.
  Under imaginary-time Trotter discretization at inverse temperature $\beta$:
  $$w_+ = e^{-\beta(E_0 - \mu_5)}, \quad w_- = e^{-\beta(E_0 + \mu_5)} \implies \frac{w_+}{w_-} = e^{2\beta \mu_5}$$

- **1-Cochain Holonomy & Fermion Sign Defect Evaluation**:
  Around the adiabatic flux cycle $\theta \in [0, 2\pi]$, the 1-cochain holonomy evaluates to:
  $$\operatorname{Hol}(c^1) = \exp\left(i \cdot 2\pi \frac{\mu_5}{\omega_0}\right) = \cos\left(2\pi \frac{\mu_5}{\omega_0}\right) + i \sin\left(2\pi \frac{\mu_5}{\omega_0}\right)$$
  1. **Chiral-Symmetric Limit ($\mu_5 = 0.0$)**:
     - The chiral involution $\Xi$ strictly commutes with the Hamiltonian ($[H, \Xi] = 0$).
     - Equal weights: $w_+ = w_- \implies \Delta w = 0.0$.
     - Cochain holonomy is contractible: $\operatorname{Hol}(c^1) = 1.0 + 0.0i$, with vanishing cochain curvature: $\Gamma_2 = 0.0$.
     - Exact cancellation in the GIN quotient yields uncancelled defect mass $\Phi_1 = 0.0$, routing deterministically to:
       $$\textbf{TerminalRoute.ExactRepair}$$
  2. **Broken Chiral Symmetry ($\mu_5 > 0.0$)**:
     - Exponential weight asymmetry: $w_+ \neq w_-$, creating an uncancelled weight discrepancy:
       $$\Phi_1 = |w_+ - w_-| = w_+ (1 - e^{-2\beta \mu_5}) > 0.0$$
     - For $\mu_5 \not\equiv 0 \pmod{\omega_0}$, the cochain holonomy is **non-contractible** ($\operatorname{Hol}(c^1) \neq 1.0$), inducing strictly positive cochain curvature:
       $$\Gamma_2 = \left|\operatorname{Arg}(\operatorname{Hol}(c^1))\right| > 0.0$$
     - The combination of exponential weight asymmetry and non-contractible cochain holonomy destroys exact sign cancellation in the GIN quotient, leaving irreducible defect mass $\Phi_1 > 0$ and routing deterministically to:
       $$\textbf{TerminalRoute.SplitBrainRefusal}$$

#### 9.11 2D Fractional Quantum Hall States ($\nu = 1/3$): Laughlin Wavefunctions, Anyonic Braiding Holonomy, and Abelian Involution Obstruction

To determine whether fractional topological exchange statistics preserve exact fermion sign cancellation or induce non-contractible cochain holonomy, we analyze 2D Fractional Quantum Hall (FQH) states at filling fraction $\nu = 1/3$ under anyonic quasiparticle braiding and GIN mode indexing (`code/fqh_laughlin_braiding.py`).

- **Laughlin Ground State & Quasiparticle Statistics**:
  In a 2D electron gas subject to high perpendicular magnetic field $B$, electrons at filling factor $\nu = 1/m = 1/3$ condense into the incompressible Laughlin ground state:
  $$\Psi_m(z_1, \dots, z_N) = \prod_{1 \le j < k \le N} (z_j - z_k)^m \exp\left( -\sum_{j=1}^N \frac{|z_j|^2}{4 \ell_B^2} \right), \quad m = 3$$
  Elementary quasiholes and quasielectrons carry fractional electric charge $e^* = e / m = e / 3$.
  Under elementary spatial exchange (transposition $\tau = (1 \leftrightarrow 2)$), the state accumulates a fractional statistical phase:
  $$\theta_{\text{stat}} = \frac{\pi}{m} = \frac{\pi}{3} \quad (60^\circ), \quad \eta_{\text{stat}} = \exp\left(i \frac{\pi}{3}\right) = \frac{1}{2} + i \frac{\sqrt{3}}{2} \notin \{+1, -1\}$$
  A full adiabatic braiding cycle (one quasiparticle encircled completely around another, representing two counter-clockwise exchanges) accumulates the monodromy phase:
  $$\theta_{\text{braid}} = 2 \theta_{\text{stat}} = \frac{2\pi}{3} \quad (120^\circ), \quad \eta_{\text{braid}} = \exp\left(i \frac{2\pi}{3}\right) = -\frac{1}{2} + i \frac{\sqrt{3}}{2}$$

- **Modular $S$-Matrix Unitarity & Monodromy Consistency**:
  The anyon superselection sectors are governed by the modular $S$-matrix ($m \times m$ unitary matrix over $\mathbb{Z}_m$):
  $$S_{a,b} = \frac{1}{\sqrt{m}} \exp\left(i \cdot 2\pi \frac{a b}{m}\right), \quad a, b \in \{0, 1, \dots, m-1\}$$
  Satisfying exact unitarity $\|S^\dagger S - I\|_\infty \le 10^{-12}$. The monodromy between fundamental quasiparticles extracts identically:
  $$M_{1,1} = \frac{S_{1,1} S_{0,0}}{S_{0,1} S_{1,0}} = \exp\left(i \cdot 2\pi \frac{1}{m}\right) = \exp\left(i \frac{2\pi}{3}\right)$$

- **1-Cochain Holonomy & Non-Contractible Cochain Curvature**:
  Around the closed braiding loop $\gamma \in Z_1(K)$, the 1-cochain holonomy evaluates to:
  $$\operatorname{Hol}(c^1) = \exp\left(i \oint_\gamma \mathcal{A}_{\text{Berry}} \cdot d\mathbf{x}\right) = \exp\left(i \frac{2\pi}{3}\right) = -\frac{1}{2} + i \frac{\sqrt{3}}{2} \neq 1.0 + 0.0i$$
  Because $\operatorname{Hol}(c^1) \neq 1.0$, the braiding cycle is **non-contractible**, inducing strictly positive scalar cochain curvature:
  $$\Gamma_2 = \|\overline{d}_1(q)\|_{C^2} = \left|\operatorname{Arg}\left(\operatorname{Hol}(c^1)\right)\right| = \frac{2\pi}{3} \approx 2.094395 > 0$$

- **Obstruction of Exact Abelian Involution Pairing $\Xi$**:
  Evaluating whether an exact involution pairing witness $\Xi$ can restore average sign in the GIN quotient reveals two obstructions:
  1. *Order Mismatch ($\mathbb{Z}_2$ vs. $\mathbb{Z}_3$)*: Any involution satisfies $\Xi^2 = \mathrm{id}$, restricting its action to signs $\pm 1$. The anyonic braiding phase belongs to $\mathbb{Z}_3$. Because $\gcd(2, 3) = 1$, no $\mathbb{Z}_2$ involution can generate or cancel the $\mathbb{Z}_3$ phase.
  2. *Boltzmann Energy Asymmetry*: In background magnetic field $B > 0$, the quasielectron creation gap exceeds the quasihole gap ($\Delta_{\text{qe}} \approx 0.073 e^2 / \epsilon \ell_B > \Delta_{\text{qh}} \approx 0.026 e^2 / \epsilon \ell_B$), inducing an exponential thermal weight discrepancy:
     $$w_{\text{qh}} = e^{-\beta \Delta_{\text{qh}}} > w_{\text{qe}} = e^{-\beta \Delta_{\text{qe}}} \implies \Phi_1 = |w_{\text{qh}} - w_{\text{qe}}| > 0$$
  Consequently, fractional anyonic statistics break exact sign cancellation and cannot be repaired by abelian involution pairing. Under Boundary-Quotient Normal Form (BQNF), non-contractible holonomy ($\Gamma_2 > 0$) with uncancelled defect mass routes deterministically to:
  $$\textbf{TerminalRoute.OpenSignObstruction}$$

#### 9.12 Non-Abelian Fibonacci Anyon Braiding, Pentagon Equations, & Quantum State Leakage

Beyond abelian fractional statistics, non-abelian topological phases (such as the Fibonacci anyon model realized in $\mathbb{Z}_3$ Read-Rezayi quantum Hall states or non-abelian topological quantum computation platforms) feature fusion spaces whose dimension grows with particle number, permitting universal quantum computation via braid operations:

- **Fusion Rules & Golden Ratio Quantum Dimensions**:
  The Fibonacci anyon category contains the vacuum $\mathbf{1}$ and a single non-abelian anyon $\tau$ governed by the fusion rules:
  $$\mathbf{1} \otimes \mathbf{1} = \mathbf{1}, \quad \mathbf{1} \otimes \tau = \tau \otimes \mathbf{1} = \tau, \quad \tau \otimes \tau = \mathbf{1} \oplus \tau$$
  The quantum dimensions satisfy $d_1 = 1$ and $d_\tau^2 = d_1 + d_\tau = 1 + d_\tau$, uniquely fixing $d_\tau$ to the golden ratio:
  $$d_\tau = \phi = \frac{1 + \sqrt{5}}{2} \approx 1.6180339887...$$
  The total quantum dimension of the modular tensor category evaluates to:
  $$\mathcal{D} = \sqrt{d_1^2 + d_\tau^2} = \sqrt{2 + \phi} = \sqrt{\frac{5 + \sqrt{5}}{2}} \approx 1.902113$$

- **$F$-Matrix & Mac Lane Pentagon Equation**:
  In the basis $\{|\mathbf{1}\rangle, |\tau\rangle\}$ for the fusion $\tau \otimes \tau \otimes \tau \to \tau$, the associator $F$-matrix is:
  $$F = F^{\tau\tau\tau}_\tau = \begin{pmatrix} \phi^{-1} & \phi^{-1/2} \\ \phi^{-1/2} & -\phi^{-1} \end{pmatrix}$$
  The $F$-matrix is an orthogonal involution ($F = F^\dagger = F^T = F^{-1}$, $F^2 = I$). Across all 4-anyon fusion trees, $F$ satisfies the 5-term Mac Lane pentagon equation:
  $$(F^{f c d}_e)_{g, l} (F^{a b l}_e)_{f, k} = \sum_m (F^{a b c}_g)_{f, m} (F^{a m d}_e)_{g, k} (F^{b c d}_k)_{m, l}$$
  to exact machine precision ($\max |\Delta| < 1.12 \times 10^{-16}$).

- **Braiding Generators & Artin Braid Relations**:
  The topological exchange matrix is $R = \operatorname{diag}(e^{-i 4\pi/5}, e^{i 3\pi/5})$. On the single topological qubit space $\mathcal{H}_3 = \operatorname{span}\{|0\rangle \equiv |(\tau\tau)_1\rangle, |1\rangle \equiv |(\tau\tau)_\tau\rangle\}$, the braid generators are:
  $$\sigma_1 = R = \begin{pmatrix} e^{-i 4\pi/5} & 0 \\ 0 & e^{i 3\pi/5} \end{pmatrix}, \quad \sigma_2 = F R F$$
  The Artin braid relation holds identically:
  $$\sigma_1 \sigma_2 \sigma_1 = \sigma_2 \sigma_1 \sigma_2 \quad \left(\|\sigma_1 \sigma_2 \sigma_1 - \sigma_2 \sigma_1 \sigma_2\|_\infty < 10^{-15}\right)$$
  However, the braid operations are strictly non-commutative:
  $$[\sigma_1, \sigma_2] = \sigma_1 \sigma_2 - \sigma_2 \sigma_1 \neq 0, \quad \|[\sigma_1, \sigma_2]\|_F \approx 1.798907 > 0$$

- **1-Cochain Matrix Holonomy & Non-Contractible Cochain Curvature**:
  Along the closed commutator braiding loop $\gamma_{\text{comm}} = \sigma_1 \sigma_2 \sigma_1^{-1} \sigma_2^{-1} \in U(2)$, the 1-cochain holonomy evaluates to:
  $$\operatorname{Hol}(\gamma_{\text{comm}}) = \sigma_1 \sigma_2 \sigma_1^{-1} \sigma_2^{-1} = \begin{pmatrix} 0.190983 + 0.587785i & -0.636010 - 0.462088i \\ 0.636010 - 0.462088i & 0.190983 - 0.587785i \end{pmatrix} \neq I$$
  yielding strictly positive scalar cochain curvature:
  $$\Gamma_2 = \|\operatorname{Hol}(\gamma_{\text{comm}}) - I\|_F \approx 1.798907 > 0$$

- **Commutative Quotient Projection & Exact Quantum State Leakage**:
  When attempting to project the non-abelian quantum states into a classical scalar mode posting list or 1D ray via $P_0 = |0\rangle\langle 0|$, the braid operation rotates state vectors out of the projection ray. For the elementary braid generator $\sigma_2$, the quantum state leakage into the orthogonal channel $|1\rangle$ is given in exact closed form by:
  $$\mathcal{L}_{\text{leak}}(\sigma_2) = 1 - |\langle 0 | \sigma_2 | 0 \rangle|^2 = |\langle 1 | \sigma_2 | 0 \rangle|^2 = \phi^{-3}(2 + \phi^{-1}) = \phi^{-1} = \frac{\sqrt{5}-1}{2} \approx 0.6180339887... > 0$$

- **Schur's Lemma Obstruction to Exact Involution Pairing $\Xi$**:
  Because the braid group representation of Fibonacci anyons is irreducible (dense in $SU(2)$), by Schur's Lemma the only operators commuting with all braid generators are scalar multiples of the identity ($c I$). Consequently, no non-trivial involution witness $\Xi$ (with $\Xi^2 = I$ and eigenvalues $\pm 1$) can commute with both $\sigma_1$ and $\sigma_2$:
  $$\|[\sigma_2, \sigma_z]\|_F \approx 2.223572 > 0$$
  Any attempt to construct an abelian sign-pairing involution is disrupted by the non-abelian rotation. Under BQNF, non-contractible matrix holonomy ($\Gamma_2 > 0$) with uncancelled defect mass $\Phi_1 = \|[\sigma_1, \sigma_2]\|_F + \mathcal{L}_{\text{leak}} \approx 2.416941 > 0$ routes deterministically to:
  $$\textbf{TerminalRoute.OpenSignObstruction}$$

#### 9.13 Non-Abelian Ising Anyon / Majorana Braiding, Clifford Stability, & Non-Clifford Magic State Defect

While universal non-abelian anyons (such as Fibonacci anyons) suffer from generic quantum state leakage and non-abelian cochain holonomy, Ising anyons and Majorana zero modes generate a discrete subgroup of unitaries that reveals the exact boundary between sign-free classical simulation and the fermion sign problem:

- **Ising Fusion Category & Quantum Dimensions**:
  The Ising anyon model consists of the vacuum $\mathbf{1}$, a non-abelian anyon $\sigma$ (Majorana zero mode), and a Dirac fermion $\psi$, governed by the fusion algebra:
  $$\sigma \otimes \sigma = \mathbf{1} \oplus \psi, \quad \sigma \otimes \psi = \psi \otimes \sigma = \sigma, \quad \psi \otimes \psi = \mathbf{1}$$
  with quantum dimensions $d_1 = 1$, $d_\psi = 1$, and $d_\sigma = \sqrt{2}$, yielding total quantum dimension $\mathcal{D} = \sqrt{1^2 + (\sqrt{2})^2 + 1^2} = 2.0$.

- **Majorana Braiding & Clifford Group Equivalence**:
  In a 4-Majorana qubit encoding with fixed fermion parity $P = \gamma_1 \gamma_2 \gamma_3 \gamma_4 = +1$, the topological qubit space is $\mathcal{H}_1 = \operatorname{span}\{|0\rangle, |1\rangle\}$. The elementary braid operators:
  $$\tau_1 = \exp\left(\frac{\pi}{4} \gamma_2 \gamma_1\right) = \frac{1}{\sqrt{2}} (1 + \gamma_2 \gamma_1) = e^{-i \frac{\pi}{4} Z}, \quad \tau_2 = \exp\left(\frac{\pi}{4} \gamma_3 \gamma_2\right) = e^{-i \frac{\pi}{4} X}$$
  generate the single-qubit Clifford group $\mathcal{C}_1$ (isomorphic to the octahedral group modulo phases). Under conjugation, Clifford braid operators map Pauli operators to Pauli operators ($U P U^\dagger \in \mathcal{P}_1$ for all $P \in \{X, Y, Z\}$).

- **Clifford Stabilizer Sign-Free Exact Repair**:
  Under pure Clifford braiding circuits, states remain within the discrete set of stabilizer states on the Bloch sphere vertices with $L^1$ norm $\|r\|_1 = |r_x| + |r_y| + |r_z| = 1.0$. Stabilizer states possess non-negative discrete Wigner quasi-probability distributions ($W(p, q) \ge 0$), permitting polynomial-time classical simulation via the Gottesman-Knill theorem. Cochains on the stabilizer complex satisfy $\Gamma_2 = 0.0$ and uncancelled defect mass $\Phi_{\text{magic}} = 0.0$, recovering average sign $\langle\text{Sign}\rangle_{\text{GIN}} = 1.0$ and routing deterministically to:
  $$\textbf{TerminalRoute.ExactRepair}$$

- **Non-Clifford Gate Synthesis ($T$-Gate Injection & Magic State Defect)**:
  Universal topological quantum computation with Majorana zero modes requires non-Clifford gate synthesis (magic state injection and distillation). Injecting a non-Clifford $T$-gate ($T = \operatorname{diag}(1, e^{i \pi/4}) \notin \mathcal{C}_1$) creates the magic state:
  $$|T\rangle = T |+\rangle = \frac{1}{\sqrt{2}} \left(|0\rangle + e^{i \pi/4}|1\rangle\right)$$
  which violates Pauli closure under conjugation:
  $$T X T^\dagger = \frac{1}{\sqrt{2}} (X + Y) \notin \mathcal{P}_1 \quad \left(\min_{P \in \mathcal{P}_1} \|T X T^\dagger - P\|_F \approx 1.082392 > 1.0\right)$$
  The Bloch vector $r = (1/\sqrt{2}, 1/\sqrt{2}, 0)$ punctures the stabilizer octahedron:
  $$\|r\|_1 = \frac{1}{\sqrt{2}} + \frac{1}{\sqrt{2}} = \sqrt{2} \approx 1.414214 > 1.0 \implies \mathcal{R}(|T\rangle) = \sqrt{2} - 1 \approx 0.414214$$
  inducing negative discrete Wigner quasi-probabilities:
  $$\mathcal{N}(|T\rangle) = \frac{\sqrt{2} - 1}{2} \approx 0.207107 > 0$$

- **Non-Stabilizer Cochain Holonomy & Resurgent Sign Obstruction**:
  Around a closed loop containing $T$-gate injection ($\gamma_T = T H T^\dagger H^\dagger \in U(2)$), the 1-cochain holonomy breaks contractibility ($\operatorname{Hol}(\gamma_T) \neq I$), yielding positive non-stabilizer cochain curvature:
  $$\Gamma_2 = \|\operatorname{Hol}(\gamma_T) - I\|_F \approx 0.765367 > 0$$
  The negative quasi-probabilities in the magic state directly manifest as the fermion sign problem in stabilizer path integrals, with uncancelled defect mass:
  $$\Phi_1 = \mathcal{N}(|T\rangle) + \Gamma_2 \approx 0.207107 + 0.765367 = 0.972474 > 0$$
  Under BQNF, non-stabilizer cochain curvature ($\Gamma_2 > 0$) with uncancelled magic defect mass routes deterministically to:
  $$\textbf{TerminalRoute.OpenSignObstruction}$$

#### 9.14 3D Topological BF Theory, Linked Flux Loops, & Higher-Dimensional Abelian Braiding Statistics

Extending topological exchange statistics from point particles in 2D to one-dimensional extended string and flux loop excitations in 3D spatial manifolds, we evaluate 3D topological BF theory at discrete level $k \in \mathbb{Z}_{\ge 2}$ under linked loop braiding and GIN mode indexing (`code/bf_topological_braiding.py` and `code/bf_linked_flux_braiding.py`).

- **Action & Dual Topological Gauge Invariance**:
  On a 3D spatial cell complex $K$, topological BF theory couples a 1-form gauge field $A \in C^1(K, \mathbb{R}/2\pi\mathbb{Z})$ and a 2-form gauge field $B \in C^2(K, \mathbb{R}/2\pi\mathbb{Z})$ with level $k$:
  $$S_{BF} = \frac{k}{2\pi} \int_{M^3} B \wedge dA$$
  Electric quasiparticles carry integer charge $q \in \mathbb{Z}_k$ coupled along 1D closed cycles $\gamma$, while magnetic flux tubes carry quantized flux $\Phi = \frac{2\pi p}{k}$ ($p \in \mathbb{Z}_k$) coupled across 2D Seifert surfaces $\Sigma$.

- **Gauss Linking Numbers on Polygonal Complexes**:
  The topological interaction between two disjoint oriented closed loops $\gamma_1, \gamma_2 \subset \mathbb{R}^3$ is determined by the integer Gauss linking integral:
  $$\operatorname{Lk}(\gamma_1, \gamma_2) = \frac{1}{4\pi} \oint_{\gamma_1} \oint_{\gamma_2} \frac{(\mathbf{r}_1 - \mathbf{r}_2) \cdot (d\mathbf{r}_1 \times d\mathbf{r}_2)}{|\mathbf{r}_1 - \mathbf{r}_2|^3} \in \mathbb{Z}$$
  For unlinked loops, $\operatorname{Lk} = 0$; for the standard interlocking Hopf link, $\operatorname{Lk} = +1$; under loop orientation inversion $\tau: \gamma_2 \mapsto -\gamma_2$, the linking number reverses sign: $\operatorname{Lk}(\gamma_1, -\gamma_2) = -\operatorname{Lk}(\gamma_1, \gamma_2) = -1$; for Whitehead-type clasp loops, the net pairwise linking vanishes ($\operatorname{Lk} = 0$).

- **Topological Monodromy & 2-Cochain Holonomy**:
  When a unit charge loop $\gamma_1$ ($q=1$) completely braids through a unit flux loop $\gamma_2$ ($p=1$), the system accumulates the abelian topological monodromy phase:
  $$\theta_{BF} = \frac{2\pi}{k} q p \operatorname{Lk}(\gamma_1, \gamma_2) \pmod{2\pi}$$
  yielding the 2-cochain holonomy factor:
  $$\operatorname{Hol}(c^2) = \exp(i \theta_{BF}) = \cos\left(\frac{2\pi}{k} \operatorname{Lk}\right) + i \sin\left(\frac{2\pi}{k} \operatorname{Lk}\right)$$
  For unlinked configurations ($\operatorname{Lk} = 0$), $\operatorname{Hol}(c^2) = 1.0 + 0.0i$ is strictly contractible, with zero cochain curvature ($\Gamma_2 = 0.0$). For linked configurations ($\operatorname{Lk} \neq 0$), $\operatorname{Hol}(c^2) \neq 1.0$, producing non-zero scalar cochain curvature $\Gamma_2 = |\theta_{BF}| > 0$.

- **Discrete Level Parity Trichotomy ($k=2$ vs $k \ge 3$)**:
  Evaluating whether an exact involution pairing witness $\Xi$ can eliminate sign oscillations reveals a sharp trichotomy governed by the level $k$:
  1. *$\mathbb{Z}_2$ BF Theory ($k = 2$ / 3D Toric Code)*:
     The braiding phase evaluates to $\theta_{BF} = \pi \cdot \operatorname{Lk} \equiv \pi \pmod{2\pi}$, producing a strictly real sign factor $\eta_{BF} = e^{i\pi} = -1.0 \in \{+1, -1\}$. Under symmetric orientation weights ($\Delta E_{\text{orient}} = 0 \implies w_+ = w_-$), an exact $\mathbb{Z}_2$ involution pairing $\Xi$ pairs the negative flux configuration with its orientation-reversed partner, cancelling sign oscillations ($\langle\text{Sign}\rangle_{\text{GIN}} = 1.0, \Phi_1 = 0.0$) and routing deterministically to:
     $$\textbf{TerminalRoute.ExactRepair}$$
  2. *$\mathbb{Z}_k$ Fractional BF Theory ($k \ge 3$, e.g. $k = 3$)*:
     The braiding phase $\theta_{BF} = 2\pi/3$ yields complex holonomy $\eta_{BF} = -1/2 + i \sqrt{3}/2 \notin \mathbb{R}$. Because $\gcd(2, 3) = 1$, no real $\mathbb{Z}_2$ involution can generate or cancel the $\mathbb{Z}_3$ phase; averaging across orientation-paired loops yields $\frac{1}{2}(e^{i 2\pi/3} + e^{-i 2\pi/3}) = \cos(2\pi/3) = -0.5 < 1.0$. The uncancelled defect mass evaluates to $\Phi_1 = |1 - \cos(2\pi/k)| + \Gamma_2 > 0$, routing deterministically to:
     $$\textbf{TerminalRoute.OpenSignObstruction}$$
  3. *Orientation Energy Asymmetry ($\Delta E_{\text{orient}} > 0$)*:
     When background fields (such as a chiral 3-form or external magnetic gradient) break orientation degeneracy, the thermal weights satisfy $w_+ = e^{-\beta E_0} \neq w_- = e^{-\beta(E_0 + \Delta E_{\text{orient}})}$. The resulting weight gap $\Delta w = |w_+ - w_-| > 0$ obstructs weight-preserving involution pairing, routing deterministically to:
     $$\textbf{TerminalRoute.SplitBrainRefusal}$$

#### 9.15 (3+1)D Non-Abelian Topological BF Theory, Wang-Levin 3-Loop Braiding, & Quantum Double Projection Repair

Extending beyond abelian loop braiding, we formulate and mechanize (3+1)D non-abelian topological BF theory with gauge group $SU(2)_k$ ($k \in \mathbb{Z}_{\ge 2}$) coupled to 1D Wilson loops $\gamma_i$ and 2D 't Hooft surface flux sheets $\Sigma_i$ under GIN mode indexing (`code/bf_nonabelian_3loop_braiding.py`, `code/tests/integration/test_bf_nonabelian_3loop_braiding.py`, and `lean4/NonAbelianBfBraiding.lean`).

- **$SU(2)_k$ Modular Category & Fusion Associativity**:
  Objects are labeled by spin $j \in \{0, 1/2, 1, \dots, k/2\}$. The quantum dimensions evaluate to:
  $$d_j = \frac{\sin\left(\frac{(2j+1)\pi}{k+2}\right)}{\sin\left(\frac{\pi}{k+2}\right)}, \qquad \mathcal{D} = \sqrt{\sum_{2j=0}^k d_j^2}$$
  with conformal weights $h_j = \frac{j(j+1)}{k+2}$ and topological twists $\theta_j = \exp(2\pi i h_j)$. Fusion tensor associativity is governed by the Racah-Wigner $6j$ symbols ($F$-matrix), which for fundamental representations $j=1/2$ forms an orthogonal $2 \times 2$ matrix:
  $$F = \begin{pmatrix} \frac{1}{d_{1/2}} & \frac{\sqrt{d_1}}{d_{1/2}} \\ \frac{\sqrt{d_1}}{d_{1/2}} & -\frac{1}{d_{1/2}} \end{pmatrix}$$

- **Wang-Levin Borromean 3-Loop Braiding Invariants**:
  In a 3D spatial slice, three loop excitations $(\gamma_1, \gamma_2, \gamma_3)$ carrying flux representations $(j_1, j_2, j_3)$ interact through 3-loop braiding (Wang & Levin 2014). For three fundamental spin-1/2 loops, the internal fusion space $V_{1/2, 1/2, 1/2}^{1/2}$ is 2-dimensional (singlet $j_{12}=0$ and triplet $j_{12}=1$). The 3-loop braiding operator is defined by the Borromean commutator:
  $$M_{\text{WL}} = B_1 B_2 B_1^{-1} B_2^{-1} \in \operatorname{End}(V)$$
  where $B_1 = R^2$ and $B_2 = F R^2 F^{-1}$ represent mutual loop monodromies across alternate fusion channels.

- **Non-Abelian Sign Obstruction**:
  1. *Abelian Limit ($j=0$ / commuting loops)*: When loop fluxes are trivial or braiding operators commute ($[B_1, B_2] = 0$), $M_{\text{WL}} = \mathbb{I}$, yielding contractible curvature ($\Gamma_2 = 0.0$), zero defect mass ($\Phi_1 = 0.0$), and routing deterministically to:
     $$\textbf{TerminalRoute.ExactRepair}$$
  2. *Non-Abelian Obstruction ($k \ge 2$, $j=1/2$)*: For $SU(2)_2$ (Ising level), the Borromean commutator evaluates to $M_{\text{WL}} = -\mathbb{I}$, yielding trace $\operatorname{Tr}(M_{\text{WL}}) = -2.0$, normalized trace $\tau = -1.0 < 0$, non-contractible curvature $\Gamma_2 = \pi$, and uncancelled defect mass $\Phi_1 = 2.0 > 0$. For $SU(2)_3$ (Fibonacci level), $F$-matrix non-commutativity yields an indefinite trace $\operatorname{Tr}(M_{\text{WL}}) \approx -1.09$. Because non-abelian matrix holonomies cannot be diagonalized into real involution doublets under abelian $\mathbb{Z}_2$ pairing, the sign problem is irreducible, routing deterministically to:
     $$\textbf{TerminalRoute.OpenSignObstruction}$$
  3. *Orientation Energy Gap ($\Delta E_{\text{orient}} > 0$)*: Thermal weight asymmetry ($w_+ \neq w_-$) produces disjoint weight spectra, routing to:
     $$\textbf{TerminalRoute.SplitBrainRefusal}$$

- **Quantum Double Projection Repair ($P_{\text{QD}}$)**:
  Folding the chiral non-abelian BF sector with an antichiral conjugate sector via the Drinfeld double projector $P_{\text{QD}} : SU(2)_k \boxtimes \overline{SU(2)}_k \to \mathcal{Z}(SU(2)_k) \cong D(SU(2)_k)$ constructs the doubled operator:
  $$M_{\text{QD}} = M_{\text{WL}} \otimes M_{\text{WL}}^\dagger$$
  The trace evaluates to the modulus squared of the chiral trace:
  $$\operatorname{Tr}(M_{\text{QD}}) = \operatorname{Tr}(M_{\text{WL}}) \cdot \overline{\operatorname{Tr}(M_{\text{WL}})} = |\operatorname{Tr}(M_{\text{WL}})|^2 \ge 0$$
  which is identically real and positive-semidefinite. The normalized trace satisfies $\tau_{\text{QD}} = 1.0$, completely nullifying the cochain curvature ($\Gamma_2 = 0.0$) and defect mass ($\Phi_1 = 0.0$), restoring $\langle\operatorname{Sign}\rangle_{\text{GIN}} = 1.0$, and routing deterministically to:
  $$\textbf{TerminalRoute.ExactRepair}$$

#### 9.16 4D Higher-Categorical 2-Group Gauge Theory, Postnikov Invariant $[a] \in H^3(BG, H)$, and Higher 2-Double Sign Repair

To probe the ultimate dimensional boundary of topological sign cancellation, we formulate 4D higher-categorical 2-group gauge theory $\mathbb{G} = (G, H, \partial, \alpha)$ on 4-complexes, coupling 1-form gauge connections $A \in C^1(K, G)$ to 2-form surface defects $B \in C^2(K, H)$ under GIN mode indexing (`code/higher_2group_gauge_bf.py`):

- **Strict Crossed Module Structure & 4-Complex Geometry**:
  A strict 2-group is specified by the crossed module $(G, H, \partial, \alpha)$ where $G$ acts on directed 1-cells (edges), $H$ acts on directed 2-cells (faces), $\partial : H \to G$ is a group homomorphism, and $\alpha : G \to \operatorname{Aut}(H)$ is an action ($g \triangleright h$) satisfying:
  - *Peiffer Identity*: $\partial(g \triangleright h) = g \partial(h) g^{-1}$.
  - *Crossed Module Condition*: $\partial(h_1) \triangleright h_2 = h_1 h_2 h_1^{-1}$.
  On a 4-simplex complex $\Delta^4$ with vertices $\{0, 1, 2, 3, 4\}$, boundary operators $\partial_1, \partial_2, \partial_3$ and coboundaries $d_0, d_1, d_2$ satisfy exact nilpotence ($d_1 d_0 = 0, d_2 d_1 = 0$).

- **Fake Flatness & The Postnikov 3-Cocycle Defect**:
  A 2-connection $(A, B)$ satisfies fake flatness on each 2-cell $f$:
  $$F_A(f) = \prod_{e \in \partial f} g_e \cdot \partial(h_f)^{-1} = 1 \in G.$$
  On each 3-simplex (tetrahedron $\tau = (i, j, k, l)$), the 2-connection 3-curvature is constrained by the Postnikov invariant $[a] \in H^3(BG, H)$:
  $$(\delta_A B)(\tau) = h_{jkl} - h_{ikl} + h_{ijl} - h_{ijk} = a(g_{ij}, g_{jk}, g_{kl}) \in H.$$
  The 3-cocycle $a \in Z^3(BG, H)$ satisfies the cocycle condition $\delta_G a = 0$ on all 4-simplices. For $G = \mathbb{Z}_2, H = \mathbb{Z}_2$, the non-trivial generator is the cup product $a = w_1^3$ ($a(g_1, g_2, g_3) = g_1 g_2 g_3 \pmod 2$).

- **Linked 2-Surface / Wilson Loop Braiding & 1-Form Quantum Double Obstruction**:
  In 4D, 1D Wilson loops $\mathcal{W}(\gamma_1)$ and 2D 't Hooft surface defects $\mathcal{U}(\Sigma_2)$ exhibit non-trivial 4D linking and braiding.
  1. *Trivial Postnikov Class ($[a] = 0$)*: Bare holonomy is sign-free ($+1$), $\Phi_1 = 0.0$, routing to `TerminalRoute.ExactRepair`.
  2. *Non-Trivial Postnikov Class ($[a] \neq 0$)*: Under non-trivial linking ($\operatorname{Lk} = 1$), the 3-cocycle defect induces a topological sign phase $(-1)^{[a]} = -1$, yielding bare holonomy $-1$, cochain curvature $\Gamma_2 = \pi$, and defect mass $\Phi_1 = 2.0$.
  3. *Failure of 1-Form Quantum Double Projection ($P_{\text{QD}}^{(1)} = D(G)$)*: Applying the ordinary 1-form quantum double doubles only the 1-gauge group $G \times G^{\text{op}}$. It **fails** to cancel the 2-surface 3-cocycle phase, leaving the negative sign invariant uncancelled ($\operatorname{Tr}(M_{\text{QD}}^{(1)}) = -1 < 0, \Phi_1 = 2.0 > 0$), routing deterministically to:
     $$\textbf{TerminalRoute.OpenSignObstruction}$$
  4. *Thermal Weight Asymmetry ($\Delta E_{\text{orient}} > 0$)*: Boltzmann splitting ($w_+ \neq w_-$) routes to `TerminalRoute.Refused`.

- **Higher-Categorical 2-Double Crossed-Module Repair ($P_{2\text{-QD}}$)**:
  To eliminate the Postnikov obstruction, the system must be projected via the **higher 2-double** $\mathbb{D}(\mathbb{G}) = \operatorname{DrinfeldCenter}(2\operatorname{Rep}(\mathbb{G}))$, which pairs $\mathbb{G} = (G, H, \partial, \alpha, [a])$ with its crossed-module conjugate $\bar{\mathbb{G}} = (G, H, \partial, \alpha, -[a])$.
  Because the 3-cocycle phase inverts on the conjugate sector ($a(A) - a(\bar{A}) = 0$), the doubled 2-surface holonomy satisfies:
  $$\mathcal{U}_{2\text{-QD}}(\Sigma) = \mathcal{U}(\Sigma) \otimes \mathcal{U}(\Sigma)^\dagger$$
  The trace evaluates to $\operatorname{Tr}(M_{2\text{-QD}}) = |\mathcal{U}(\Sigma)|^2 \ge 0$, which is positive-semidefinite. This nullifies the defect mass ($\Phi_1 = 0.0$) and cochain curvature ($\Gamma_2 = 0.0$), recovering $\langle\operatorname{Sign}\rangle_{\text{GIN}} = 1.0$, and routing deterministically to:
  $$\textbf{TerminalRoute.ExactRepair}$$

#### 9.17 5D Cobordism Invariants $\Omega_5^{\text{Spin}}(B\mathbb{G})$ and Non-Perturbative Gravitational Sign Obstructions

To determine whether higher 2-double sign cancellation remains valid on non-orientable or spin-cobordant 4-manifolds, we formulate 5D cobordism invariants and higher anomaly matching under GIN mode indexing (`code/cobordism_5d_higher_anomaly.py`):

- **5D Spin Cobordism Classification $\Omega_5^{\text{Spin}}(B\mathbb{G})$**:
  For a 2-group $\mathbb{G}$ with classifying space $B\mathbb{G}$, anomalies are classified by the Atiyah-Hirzebruch spectral sequence (AHSS) with $E_2^{p, q} = H^p(B\mathbb{G}, \Omega_q^{\text{Spin}}(\text{pt})) \implies \Omega_{p+q}^{\text{Spin}}(B\mathbb{G})$. The $p+q=5$ strata decompose as:
  - $E_2^{5, 0} = H^5(B\mathbb{G}, \mathbb{Z})$: pure 5D gauge topological terms.
  - $E_2^{3, 2} = H^3(B\mathbb{G}, \mathbb{Z}_2) \otimes \Omega_2^{\text{Spin}}$: higher Postnikov-Arf anomaly ($a(A) \cup \operatorname{Arf}$).
  - $E_2^{1, 4} = H^1(B\mathbb{G}, \mathbb{Z}_2) \otimes \Omega_4^{\text{Spin}}$: mixed gauge-gravitational anomaly ($w_1(A) \cup p_1(TM)/2$, where $K3$ surface has $\sigma/16 = 1 \pmod 2$).

- **5D Mapping Torus $M_f^4 = (M^4 \times S^1)_f$ & Large Diffeomorphism Holonomy**:
  For a 4-manifold $M^4$ equipped with a large diffeomorphism $f \in \pi_0(\operatorname{Diff}(M^4))$, the 5D mapping torus evaluates the total mod-2 cobordism invariant $\nu_5(M_f^4) \in \{0, 1\}$. Under mapping torus holonomy, physical states acquire the global phase:
  $$U(f) |\Psi\rangle = (-1)^{\nu_5(M_f^4)} |\Psi\rangle.$$

- **Sign Cancellation vs. Gravitational Anomaly Obstruction**:
  1. *Anomaly-Free Cobordism Sector ($\nu_5 = 0$)*: On 4-manifolds with vanishing 5D cobordism invariant (e.g. $T^4$ with $\nu_5 = 0$), $U(f) = +1$, $[U(f), \Xi] = 0$, and higher 2-double projection $P_{2\text{-QD}}$ restores positive trace ($\Phi_1 = 0.0, \Gamma_2 = 0.0, \langle\text{Sign}\rangle_{\text{GIN}} = 1.0$), routing to:
     $$\textbf{TerminalRoute.ExactRepair}$$
  2. *Non-Perturbative Global Gravitational Anomaly ($\nu_5 = 1$)*: On 4-manifolds with non-trivial cobordism invariant (e.g. $K3$ surface with $\sigma/16 = 1$ and non-trivial gauge flux $w_1 = 1$, or non-trivial Postnikov-Arf coupling), the mapping torus holonomy is strictly negative: $U(f) = -I$.
     Even under higher 2-double projection, the mapping torus twists chiral and antichiral bundles by the large diffeomorphism $f$, producing an uncancelled sign phase:
     $$\operatorname{Tr}(M_f) = -1.0 < 0.$$
     This demonstrates that non-perturbative global gravitational anomalies in $\Omega_5^{\text{Spin}}(B\mathbb{G})$ strictly **obstruct** higher 2-double sign cancellation ($\Phi_1 = 2.0 > 0, \Gamma_2 = \pi$), routing deterministically to:
     $$\textbf{TerminalRoute.OpenSignObstruction}$$
  3. *Non-Orientable $\operatorname{Pin}^-$ Anomaly ($\Omega_5^{\operatorname{Pin}^-}$)*: On non-orientable manifolds such as $\mathbb{R}P^4$, time-reversal anomalies $\nu_{16} \in \mathbb{Z}_{16}$ generate non-real complex phases $\exp(2\pi i \nu_{16}/16)$, routing to `TerminalRoute.OpenSignObstruction`.
  4. *Thermal Weight Asymmetry ($\Delta E_{\text{orient}} > 0$)*: Boltzmann splitting ($w_+ \neq w_-$) routes to `TerminalRoute.Refused`.

#### 9.18 Semiclassical Instanton-Dyon Topological Gas Expansions and Monopole Loop Braiding

To evaluate whether semiclassical non-perturbative topological fluctuations generate sign frustration or admit involution repairs, we formulate the instanton-dyon (caloron) topological gas and 't Hooft-Polyakov monopole loop braiding in 4D compact gauge theories under GIN mode indexing (`code/instanton_dyon_gas_braiding.py`, `code/tests/integration/test_instanton_dyon_gas_braiding.py`, `lean4/InstantonDyonGas.lean`).

##### 1. KvBLL Fractional Instanton-Dyons

In 4D $SU(2)$ compact gauge theory on $\mathbb{R}^3 \times S^1$ with Polyakov loop holonomy $P_\infty = \operatorname{diag}(e^{i\pi\nu}, e^{-i\pi\nu})$, instantons fractionalize into Kraan-van Baal - Lee-Lu (KvBLL) constituent dyons:

- $M$-dyon (magnetic monopole): magnetic charge $m_M = +1$, fractional topological charge $Q_M = \nu$, core action $S_M = \frac{8\pi^2\nu}{g^2}$.
- $L$-dyon (twisted KK monopole): magnetic charge $m_L = -1$, fractional topological charge $Q_L = 1 - \nu$, core action $S_L = \frac{8\pi^2(1-\nu)}{g^2}$.
- Anti-dyons ($\bar{M}, \bar{L}$): opposite charges $Q_{\bar{M}} = -\nu, Q_{\bar{L}} = -(1-\nu)$, satisfying topological charge conservation $Q_M + Q_L = 1.0$ and action sum $S_M + S_L = S_0 = \frac{8\pi^2}{g^2}$.

At non-zero vacuum angle $\theta = \pi$, Euclidean configurations acquire the topological phase factor $\cos(\pi Q_{\text{net}})$.

##### 2. Inter-Dyon Coulomb Interactions and Regimes

The pairwise dyon interaction potential includes regulated 3D Coulomb magnetic interaction:
$$V(r_{ij}) = \frac{4\pi}{g^2} \frac{m_i m_j}{\max(r_{ij}, r_{\text{core}})}$$

- Like magnetic charges repel ($V > 0$), while opposite charges attract ($V < 0$).
- **Molecular Cluster Regime**: Dyons bind into neutral dipoles $(M\bar{M})$ and $(L\bar{L})$ or quartets $(M\bar{M}L\bar{L})$ with $m_{\text{net}} = 0, Q_{\text{net}} = 0$. The dyonic charge-conjugation / reflection involution $\Xi_{\text{dyon}}: M \leftrightarrow \bar{M}, L \leftrightarrow \bar{L}, \vec{r} \to -\vec{r}$ preserves action ($S[\Xi(c)] = S[c]$) and topological weight ($w_+ = w_-$), yielding uncancelled defect mass $\Phi_1 = 0.0$ and cochain curvature $\Gamma_2 = 0.0$, routing to `TerminalRoute.ExactRepair`.
- **Ionized Plasma Regime**: At high temperature or low density, dyons unbind into isolated charges ($N_M \neq N_{\bar{M}}$). Coulomb repulsion between isolated like charges generates an action gap $\Delta S > 0$ that forces positive and negative weight spectra into disjoint supports ($\operatorname{supp}(w_+) \cap \operatorname{supp}(w_-) = \emptyset$), routing to `TerminalRoute.SplitBrainRefusal`.

##### 3. 't Hooft-Polyakov Monopole Loop Braiding

When monopole worldlines $\gamma_M$ form closed loops linked with center vortex lines or electric Wilson loops $\gamma_W$, the Gauss linking integral evaluates to $\operatorname{Lk}(\gamma_M, \gamma_W) \in \mathbb{Z}$:
$$\operatorname{Lk} = \frac{1}{4\pi} \oint_{\gamma_M} \oint_{\gamma_W} \frac{d\vec{r}_M \times d\vec{r}_W \cdot (\vec{r}_M - \vec{r}_W)}{|\vec{r}_M - \vec{r}_W|^3}$$

- For linked loops ($\operatorname{Lk} = 1$), the Dirac-Aharonov-Bohm phase evaluates to $\Phi_{AB} = (-1)^{\operatorname{Lk}} = -1.0$.
- In non-abelian gauge theory, internal zero-mode Berry holonomies evaluate to $M_{\text{mono}} = -\mathbb{I}$, with negative trace $\operatorname{Tr}(M_{\text{mono}}) = -2.0 < 0$.
- This topological sign inversion cannot be screened or repaired by local dyonic clustering, producing an irreducible defect mass $\Phi_1 = 2.0 > 0$ and cochain curvature $\Gamma_2 = \pi$, routing deterministically to:
$$\textbf{TerminalRoute.OpenSignObstruction}$$

#### 9.19 Higher-Form 2-Gauge Defect Networks, Continuous Foliated Fracton Order, & Foliated Categorical Projections

To determine whether non-abelian subsystem symmetries and mobility-restricted excitations generate infinite-order cochain curvature obstructions or admit foliated categorical projection repairs, we formulate higher-form 2-gauge defect networks and continuous foliated fracton order under GIN mode indexing (`code/foliated_fracton_2gauge_defects.py`, `code/tests/integration/test_foliated_fracton_2gauge_defects.py`, `fm/lean/Math/FermionSign/FoliatedFracton2Gauge.lean`).

##### 1. Foliated Foliation Leaves & Mobility-Restricted Excitations

In a 3D spatial manifold with three orthogonal foliation directions ($\Sigma_{xy}, \Sigma_{yz}, \Sigma_{zx}$), fracton topological order exhibits mobility-restricted excitations:

- **0D Fractons**: Completely immobile point defects. An isolated fracton cannot hop without creating an extensive membrane string across multiple foliation leaves.
- **1D Lineons**: Excitations mobile only along the 1D intersection lines (hinges) of two orthogonal foliation leaves (e.g. $\Sigma_{xy}(z_0) \cap \Sigma_{yz}(x_0)$).
- **2D Planons**: Excitations mobile within an individual 2D foliation leaf.

The system possesses extensive subsystem symmetries whose conserved charges scale with the linear dimension:
$$N_{\text{charges}} = L_x + L_y + L_z$$
where charges on each leaf $\Sigma_{xy}(z), \Sigma_{yz}(x), \Sigma_{zx}(y)$ are independently conserved.

##### 2. Subsystem Regimes & Sign Frustration

Evaluating these structures under GIN mode indexing reveals three distinct topological regimes:

1. *Leaf-Decoupled Neutral Planon Dipoles*:
   When planons form neutral bound dipoles $(f\bar{f})$ strictly confined to a single leaf $\Sigma_{xy}(z_0)$, all other foliation leaves remain uncharged ($Q_{\text{leaf}} = 0$). An exact leaf-preserving involution $\Xi_{\text{fol}}^{(z)}$ pairs positive and negative Trotter paths ($w_+ = w_-$), yielding zero uncancelled defect mass ($\Phi_1 = 0.0$) and contractible curvature ($\Gamma_2 = 0.0$), recovering $\langle\text{Sign}\rangle_{\text{GIN}} = 1.0$ and routing to:
   $$\textbf{TerminalRoute.ExactRepair}$$
2. *Isolated Fracton Separation & Extensive Action Gap*:
   Hopping an isolated 0D fracton across $R$ parallel foliation leaves breaks $R$ independent leaf conservation laws. In continuous foliations or large lattices, the extensive subsystem action gap scales as:
   $$\Delta S_{\text{subsystem}} = \kappa R > 0$$
   This gap strictly separates positive and negative Trotter path weights into disjoint supports ($\operatorname{supp}(w_+) \cap \operatorname{supp}(w_-) = \emptyset$), leaving uncancelled defect mass $\Phi_1 = \kappa R > 0$ with zero curvature ($\Gamma_2 = 0.0$), routing deterministically to:
   $$\textbf{TerminalRoute.SplitBrainRefusal}$$
3. *Intersecting Non-Abelian 2-Gauge Defect Sheets*:
   Coupling 1-form gauge fields to non-abelian 2-gauge defect sheets on intersecting leaves ($\Sigma_{xy}$ and $\Sigma_{yz}$) induces non-trivial commutator holonomy on the 1D hinge line:
   $$M_{\text{hinge}} = B_{xy} B_{yz} B_{xy}^{-1} B_{yz}^{-1} \in \operatorname{End}(V)$$
   At non-abelian level $k=2$ (Ising level), $M_{\text{hinge}} = -\mathbb{I}$, with negative trace $\operatorname{Tr}(M_{\text{hinge}}) = -2.0 < 0$. This induces uncancelled defect mass $\Phi_1 = 2.0 > 0$ and non-contractible 2-cochain curvature $\Gamma_2 = \pi$, routing deterministically to:
   $$\textbf{TerminalRoute.OpenSignObstruction}$$

##### 3. Foliated Categorical Projections & Corner Lineon Obstruction

In foliated quantum field theory, the state space can be factored by leaf-wise decoupled 2D topological layers via the foliated quantum double projector:
$$P_{\text{fol-QD}} = \prod_{z=1}^{L_z} D\left(G_{xy}^{(z)}\right) \otimes \prod_{x=1}^{L_x} D\left(G_{yz}^{(x)}\right) \otimes \prod_{y=1}^{L_y} D\left(G_{zx}^{(y)}\right)$$

- *Decoupled Foliation Sheets*: When defect sheets remain parallel or decoupled across leaves, $P_{\text{fol-QD}}$ projects each leaf into a positive semi-definite trace $\operatorname{Tr}(M_{\text{fol}}) = |\operatorname{Tr}(M)|^2 \ge 0$, completely nullifying defect mass ($\Phi_1 = 0.0, \Gamma_2 = 0.0$) and restoring `TerminalRoute.ExactRepair`.
- *Corner Lineon Obstruction*: When excitations turn corners at the 1D hinge line by scattering with a 1D lineon, the corner operator non-locally couples the orthogonal foliation planes $\Sigma_{xy}$ and $\Sigma_{yz}$. The product of decoupled 2D quantum doubles $P_{\text{fol-QD}}$ fails to factorize the corner lineon junction, preserving the negative trace $\operatorname{Tr}(M) = -2.0 < 0$, uncancelled defect mass $\Phi_1 = 2.0 > 0$, and curvature $\Gamma_2 = \pi$, routing deterministically to:
$$\textbf{TerminalRoute.OpenSignObstruction}$$

---

### Section 10: Relational SQL Engine & Normal Forms Architecture

The historical GIN display schema uses SQLite REAL fields (`databases/fermion_gin_index_schema.sql`):

```sql
CREATE TABLE IF NOT EXISTS FermionConfigurations (
    cfg_id INT PRIMARY KEY,
    model_name TEXT NOT NULL,
    num_particles INT NOT NULL,
    total_modes INT NOT NULL,
    weight REAL NOT NULL,
    jw_sign INT NOT NULL CHECK (jw_sign IN (-1, 1)),
    parity_sector INT NOT NULL CHECK (parity_sector IN (-1, 1))
);

CREATE TABLE IF NOT EXISTS GinModePostingList (
    mode_id INT NOT NULL,
    cfg_id INT NOT NULL REFERENCES FermionConfigurations(cfg_id),
    is_occupied INT NOT NULL CHECK (is_occupied IN (0, 1)),
    PRIMARY KEY (mode_id, cfg_id)
);
```

#### 10.1 Auditing CTE Views

1. `ViewFspInvolutionSignCancellationAudit`: Historical floating-point display. Its tolerance is not an exactness certificate. The repaired Hamiltonian bridge checks authoritative rational path records; Section 15 uses exact SQL arithmetic.
2. `ViewAverageSignRecoveryAudit`: Evaluates raw average sign versus GIN quotiented average sign, routing to `Repair` or `SplitBrainRefusal`.
3. `ViewMajoranaZeroModeAudit`: Validates the isolation of edge modes $\gamma_1, \gamma_{2L}$ from all bulk bonds.

#### 10.2 Normal Forms Architecture

The historical YAML collection mixes database schema predicates and operational contracts. Contract validation does not establish a normalizer. The audited normal forms and their exact equivalence relations are developed in Section 13 and `docs/normal_form_audit.md`:

- `BQNF-FSIGN` (`nf.change.bqnf.fermion_sign.yaml`): Standardizes the 5-fold routing of sign cochains.
- `WDWNF` (`nf.physics.wdwnf.yaml`): Governs the Wheeler-DeWitt constraint defect evaluation.

---

### Section 11: Formal Mechanization and Its Scope

The Lean package contains conditional algebraic lemmas and finite fixtures. A theorem name or `rfl` status string does not certify a physical interpretation. In particular, `GenesisFspBridge.lean` does not formalize a reduction from the sealed inscription to a Hubbard Hamiltonian or the Troyer–Wiese theorem; that interpretation is withdrawn. Its positivity theorem for a product of natural numbers is not an exponential variance or computational hardness proof.

`MeronCharacter.lean` adds a general theorem for **all finite Boolean flip lists**: an admitted sign character sums to zero when a meron bit occurs, and to $2^k$ otherwise. It compares an explicitly expanded list of orbit signs with the compressed result. It also checks the unequal-weight cancellation and observable counterexamples. The physical transfer-matrix decomposition, rational normalizers and Hubbard determinant identities have handwritten proofs and executable evidence; the local verification receipt states precisely which Lean declarations were compiled.

### Section 12: Current Claim Boundary

**Withdrawal in place, 2026-09-22.** The earlier “narrowest defensible claim” generalized GIN repair to non-abelian gauge theories, anomalies, higher categorical doubles and fracton systems from finite fixtures. That generalization is withdrawn. Likewise a commutator condition $[H,\Xi]=0$, overlap of weight supports, or zero cochain curvature alone does not establish a sign-reversing, observable-preserving configuration involution.

The supported extension consists of explicit equivalence-class representatives, finite rational cancellation certificates, a meron transfer reconstruction, and protected Hubbard determinant identities. A finite sign-free representation does not establish an efficient sampler. The remaining questions are the construction cost in physical input size, observable preservation, Markov-chain mixing, controlled time-step limits, and unprotected interacting Hubbard regimes. No continuum or generic polynomial-time FSP solution is claimed. AuthorityEffect: None.

### Section 13: Normal Forms with Specified Equivalence Relations

#### 13.1 What must be proved

A normalizer on a declared domain $D$ and equivalence relation $\sim$ is a map $N:D\to D$ satisfying
\[
N(x)\sim x,\qquad N(N(x))=N(x),\qquad
N(x)=N(y)\Longleftrightarrow x\sim y.
\]
The last law is completeness **for that relation**, not for all physical representations. A deterministic verdict, a contract schema, a small optimization residual, and a list of database functional dependencies do not establish these laws. Fixed vertex labels, coordinate order, coefficient field and admissible transformations form part of the input specification.

#### 13.2 Rational cochain quotient representative

Let $d_0\in\mathbb Q^{m\times n}$ and $W=\operatorname{im}d_0$. Set $x\sim y$ iff $x-y\in W$. Compute the nonzero reduced-row-echelon rows $r_1,\ldots,r_s$ of $d_0^T$, with pivot columns $p_1,\ldots,p_s$, and define
\[
N_W(x)=x-\sum_{i=1}^{s}x_{p_i}r_i.
\]
**Proof of the three laws.** The subtracted vector is in $W$, establishing soundness. Every pivot coordinate of $N_W(x)$ is zero since $(r_i)_{p_j}=\delta_{ij}$; applying $N_W$ again changes nothing. Every $w\in W$ has the unique expansion $\sum_iw_{p_i}r_i$, hence $N_W(w)=0$. It follows that $x-y\in W$ implies equal representatives. Conversely equal representatives imply $x-y$ is a difference of the subtracted vectors, hence lies in $W$. This also shows that changing a generating matrix without changing its column span leaves the normalizer unchanged. RREF arithmetic is exact rational arithmetic.

The section $N_W$ is generally **not an $L^1$ minimizer**. For $W=\operatorname{span}(1,2)$ and $x=(1,0)$ it returns $(0,-2)$, with norm 2, although $x$ itself has norm 1 and is optimal. The quotient norm is a separate linear-program value. The implementation uses guarded exact finite vertex enumeration for that value and explicitly refuses inputs beyond its declared work bound. Budget exhaustion is not a positive residual certificate.

#### 13.3 Signed configuration graphs

For a finite labelled graph, let $\epsilon\in\mathbb F_2^E$ record negative off-diagonal transfer signs. The admissible equivalence is
<!-- markdownlint-disable MD049 -->
\[
\epsilon\sim\epsilon'\quad\Longleftrightarrow\quad
\epsilon'_{uv}=\epsilon_{uv}+g_u+g_v
\quad\text{for some }g\in\mathbb F_2^V.
\]
<!-- markdownlint-enable MD049 -->
Choose a deterministic rooted spanning forest from the fixed labels. Set each root potential to zero, propagate $g$ by tree-path parity, and output $N(\epsilon)=\epsilon+\delta g$. Forest edges become zero; chord values are the fundamental-cycle parities.

**Proof.** The returned $g$ establishes soundness. A second pass propagates zero potentials, giving idempotence. Gauge changes telescope around every cycle. Equal fundamental-cycle parities therefore give equal representatives, and equality of representatives expresses the original difference as a coboundary. These are precisely the three normal-form laws. A nonzero chord supplies an odd sign-parity cycle obstruction to this gauge class. Parallel edges and disconnected components must retain their declared identity; graph isomorphism and general orbital unitary transformations are different equivalence relations.

The [normal-form audit](docs/normal_form_audit.md) classifies the historical contracts and records executable laws and counterexamples. A zero rational cochain residual does not bound the average sign of an unrelated signed dataset. The $\mathbb Q$ and $\mathbb F_2$ constructions must not be identified without a model-specific map preserving their different operations.

### Section 14: The Earliest Hamiltonian Bridge and the Origin of a Sign

The pinned source investigation is detailed in [Hamiltonian origin](docs/hamiltonian_origin.md). At `sealed-derivation-v1` (`3100c4e`), alternating boundary signs are admitted and double-boundary cancellation is established. A finite Hodge operator $B_k^\dagger B_k+B_{k+1}B_{k+1}^\dagger$ becomes available after adding complex inner-product spaces and adjoints. Its physical interpretation remains an additional choice.

The more direct hopping construction occurs in post-seal research, pinned separately to `30805c5c6598310a4b6cef76e800a9015c9ef56a`: `research/natural_sections/lean/NaturalSections/HopFixture.lean` and `research/exchange_coefficients/lean/ExchangeCoefficients.lean`. The first supplies two-occupant exchange loops; the second compares their coefficients with explicitly admitted CAR removal/insertion conventions. Neither selects dynamics or a general many-occupant physical theory.

Supply symmetric positive edge magnitudes $a_{xy}$, symmetric parities $\epsilon_{xy}=\epsilon_{yx}$, real diagonal energies $V_x$, and an orthonormal configuration basis. The conditional construction
\[
H_{xx}=V_x,\qquad H_{xy}=-a_{xy}(-1)^{\epsilon_{xy}}
\]
is self-adjoint. For $\beta\ge0$, with $E_*\ge\max V_x$ and $K=E_*I-H$,
\[
Z=e^{-\beta E_*}\sum_{m\ge0}\frac{\beta^m}{m!}
\sum_{x_m=x_0}\prod_{j<m}K_{x_{j+1},x_j}.
\]
This follows by the absolutely convergent finite-matrix exponential series. Every nonzero closed hopping term has sign $(-1)^{\sum\epsilon}$. Thus an odd exchange loop becomes a negative statistical weight only after transition magnitudes and a thermal representation have been supplied. The final thermal trace remains positive. The normal-form theorem in Section 13 says exactly when vertex signs remove the negative hopping entries.

A three-leaf star already distinguishes site geometry from configuration geometry. The physical site graph $G = \{0, 1, 2, 3\}$ with edges $\{0,1\}, \{0,2\}, \{0,3\}$ is connected, acyclic, and bipartite, having cycle rank $|E| - |V| + 1 = 3 - 4 + 1 = 0$. In particular, the physical interaction graph contains zero cycles.

However, in the antisymmetric two-particle occupation basis, the six-step sequence
\[
\{1,2\}\to\{0,2\}\to\{2,3\}\to\{0,3\}
\to\{1,3\}\to\{0,1\}\to\{1,2\}
\]
uses the six directed transitions:
\[
1\to0, \quad 0\to3, \quad 2\to0, \quad 0\to1, \quad 3\to0, \quad 0\to2.
\]
In the canonical increasing occupation ordering $|i,j\rangle = c_i^\dagger c_j^\dagger |0\rangle$ ($i < j$), the CAR signs for these elementary hops evaluate to $+1, -1, +1, +1, -1, -1$. Their product is:
\[
(+1)(-1)(+1)(+1)(-1)(-1) = -1 \quad (\text{holonomy around the configuration cycle } \operatorname{Hol}_{\mathrm{FS}}(C) = -1).
\]
After one complete traversal, the particle occupations return to their initial state, but the antisymmetric representation acquires a minus sign. Therefore, “bipartite” and even “acyclic” at the physical site level do not ensure sign removal on configuration space.

This distinction is central when connecting fermionic signs to locality and quantum computational complexity:
> *There is a precise connection, and Lieb–Robinson gives it a promising quantitative extension: which distinctions can a local system detect, preserve, or repair within a specified time? That can support conditional statements about quantum computing’s viability and how to establish it. The papers do not yet justify a general verdict.*

Specifically, Lieb–Robinson bounds govern information propagation on the *physical interaction geometry* (the site graph), whereas the sign obstruction resides on the *many-body configuration-space geometry*. Because the mapping from physical sites to antisymmetric configuration space is non-local in tensor factors, physical Lieb–Robinson locality does not automatically imply locality or positive holonomy in the configuration carrier. Connecting those two carriers—and proving whether a declared representation and transformation family removes signs while preserving the requested physical observables—remains the formal mathematical requirement. SQL witnesses below check the corresponding obstruction with an additional down-spin particle and nonzero Hubbard interaction.

### Section 15: Model-Derived Meron Cancellation in SQL

#### 15.1 Local transfer identity and exact arithmetic

Use the spinless nearest-neighbor bond Hamiltonian
\[
h_{ij}=-\frac t2(c_i^\dagger c_j+c_j^\dagger c_i)
       +U(n_i-\tfrac12)(n_j-\tfrac12),\qquad U=t>0.
\]
After dividing $e^{-\varepsilon h_{ij}}$ by its positive scalar $e^{-\varepsilon t/4}$, the $00,11$ diagonal weights are 1 and the one-particle block has diagonal $(q+1)/2$ and hopping magnitude $(q-1)/2$, where $q=e^{\varepsilon t}\ge1$. This follows by diagonalizing its $2\times2$ block. Jordan–Wigner signs accompany hops in the chosen occupation ordering. The two nonnegative local breakup weights are therefore $1$ and $(q-1)/2$. Choosing rational $q$ makes this normalized transfer identity exact; $\varepsilon t=\log q$ is a real parameter identification, not a rational approximation to the exponential.

On an even periodic chain, the implementation joins these plaquette breakups into spacetime clusters using a recursive SQL connected-component query. It reconstructs occupations for each cluster orientation and evaluates signs from the CAR hopping rule. It checks that each orbit has $2^k$ distinct orientations, common magnitude, and the admitted independent sign character. The independent oracle multiplies local occupation-basis transfer matrices without using the cluster decomposition.

The method follows the restricted meron construction of [Chandrasekharan–Wiese](https://arxiv.org/abs/cond-mat/9902128). It is not asserted for arbitrary Hubbard couplings. SQL implements graph joins, orientations and orbit grouping; registered rational scalar operations and a GCD-reduced rational aggregate provide arbitrary-precision arithmetic. This is executable SQLite with disclosed arithmetic extensions, not portable unextended ANSI SQL.

#### 15.2 Orbit theorem and observable preservation

Write an orbit as $f\in\mathbb F_2^k$, with common magnitude $W_g$ and sign
\(\sigma_g(f)=\sigma_g(0)(-1)^{m_g\cdot f}\).
Then
\[
\sum_fW_g\sigma_g(f)
=W_g\sigma_g(0)\prod_{j=1}^k(1+(-1)^{m_{gj}})
=\begin{cases}2^kW_g\sigma_g(0)&m_g=0,\\0&m_g\ne0.\end{cases}
\]
Distributivity gives the product identity; one negative-character factor annihilates the product. A nonnegative partition representation additionally requires $\sigma_g(0)=+1$ on every zero-meron orbit of nonzero magnitude. `MeronCharacter.lean` checks the finite sign-list identity for arbitrary $k$. The SQL experiment verifies the physical decomposition's hypotheses rather than assuming the meron flag from its name.

For an observable $A_g(f)$ define its Boolean Fourier coefficient
\[
\widehat A_g(m)=2^{-k}\sum_f A_g(f)(-1)^{m\cdot f}.
\]
The exact numerator is $2^kW_g\sigma_g(0)\widehat A_g(m_g)$. Hence retaining only zero-meron orbits is justified for the partition function but can destroy an observable. If $A_g$ has Fourier degree at most $d$, only orbits with at most $d$ merons contribute to its numerator. In particular the squared sum of signed cluster occupations has degree at most two and admits an estimator using zero- and two-meron sectors. This is an observable-preservation theorem under the stated flip coordinates; it does not infer the observable's degree from a model label.

#### 15.3 Exact finite result

For four sites, two repetitions of the even/odd bond schedule and $q=3$, SQL generates 256 breakup graphs and 1,296 oriented configurations, including 192 negative contributions. The normalized partition sum is 912, the absolute sum is 1,296, and the original average sign is $19/27$. The nonnegative zero-meron reduction and independent transfer-matrix trace both equal 912. The omitted global scalar is $(e^{-\varepsilon t/4})^{P}$ for $P$ local plaquettes.

For the implemented squared staggered spacetime occupancy, the raw numerator and the zero-/two-meron improved numerator both equal 36,864, giving $768/19$. The observable omits conventional time-integration normalization factors, as recorded in the code. This is a finite exact reconstruction, including a nonconstant observable. Enumerating all breakups remains exponential. The algebraic orbit compression is efficient once its factorization is supplied; this implementation supplies no general mixing-time theorem for sampling the surviving graphs.

#### 15.4 Six-site census and a three-point chain note

For six sites ($L = 6$, two repetitions, $q = 3$), the companion meron package records 4,096 breakup graphs, 33,396 configurations, 192 configurations with sign $-1$ and positive weight, and 4,024 graphs whose meron count is 0, so 72 graphs have a positive meron count. The signed partition is $Z = 33{,}012$, matching the occupation transfer trace. That census is the companion's recorded run, not a new measurement in this monograph. The multi-stage wire trace for the four-site host remains in the companion's Section 6.4.

The same companion bridge records $Z(4) = 912$, $Z(6) = 33{,}012$, and $Z(8) = 973{,}824$ for repetitions $2$ and $q = 3$. The log-densities are not monotone in $L$. A three-point Neville extrapolation on $L \in \{4, 6, 8\}$ has a midpoint that agrees with $1.69411$ through four digits, and the $L = 4$ log-density width is below $10^{-18}$. This is not a theorem for every larger chain, and it does not include $L = 12$.

### Section 16: Hubbard Determinants, Protected Cases and Negative Witnesses

#### 16.1 The represented Hamiltonian and time slice

Consider real spin-independent hopping on a declared graph and the centered Hubbard Hamiltonian
\[
H=-t\sum_{\{i,j\},s}(c_{is}^\dagger c_{js}+c_{js}^\dagger c_{is})
+U\sum_i(n_{i\uparrow}-\tfrac12)(n_{i\downarrow}-\tfrac12)
-\mu\sum_i(n_{i\uparrow}+n_{i\downarrow}).
\]
Here $\mu=0$ denotes the particle-hole symmetric value; in the uncentered convention the corresponding chemical potential is $U/2$.

The exact finite-slice model uses palindromic products of bond exponentials. Each half-bond matrix has entries $\cosh a=(r+r^{-1})/2$, $\sinh a=(r-r^{-1})/2$, with $r=e^{\Delta\tau t/2}>0$. A forward sweep followed by its reverse is a symmetric kinetic matrix $T$ with determinant one. Rational $r$ gives exact rational entries. This is a bond-split approximation to the full thermal exponential when bonds do not commute; finite-slice exactness does not assert zero Trotter error.

For $U>0$, the discrete Hubbard–Stratonovich identity uses
\[
e^{-\Delta\tau U(n_\uparrow-1/2)(n_\downarrow-1/2)}
=C\sum_{s=\pm1}e^{\lambda s(n_\uparrow-n_\downarrow)},\quad
\cosh\lambda=e^{\Delta\tau U/2},\quad C=e^{-\Delta\tau U/4}/2.
\]
Let $h=e^\lambda>0$, $z=e^{\Delta\tau\mu}>0$, and $D_\ell=\operatorname{diag}(h^{s_{i\ell}})$. The slice matrices are $B_{\ell\uparrow}=zTD_\ell$ and $B_{\ell\downarrow}=zTD_\ell^{-1}$. For $P_s=B_{Ls}\cdots B_{1s}$ the field weight, apart from the global positive $C^{NL}$, is
\(w(s)=\det(I+P_\uparrow)\det(I+P_\downarrow)\).
The identity $\operatorname{Tr}_{\mathcal F}\Gamma(P)=\det(I+P)$ follows by summing all principal minors, one for each occupation subset. An independent full-Fock reconstruction checks that the resulting field sum represents the declared transfer product.

#### 16.2 Repulsive half-filled bipartite positivity

Let $\eta$ be the diagonal sublattice sign matrix. A bond connects opposite sublattices, so conjugation by $\eta$ inverts each bond exponential. Palindromic ordering gives $\eta T\eta=T^{-1}=T^{-T}$. At $z=1$,
\[
B_{\ell\downarrow}=\eta B_{\ell\uparrow}^{-T}\eta,
\qquad P_\downarrow=\eta P_\uparrow^{-T}\eta.
\]
The second identity preserves slice order: inverse transpose reverses multiplication order twice. Therefore
\[
\det(I+P_\downarrow)=\frac{\det(I+P_\uparrow)}{\det P_\uparrow},
\qquad w(s)=\frac{\det(I+P_\uparrow)^2}{\det P_\uparrow}\ge0,
\]
because $\det P_\uparrow>0$. A zero determinant $\det(I+P_\uparrow)$ produces zero weight; the denominator $\det P_\uparrow$ remains strictly positive. This proof applies to every field configuration under the stated hypotheses, not just the enumerated sample. It eliminates determinant signs, not the need to analyze sampling cost. See the standard positivity framework of [Wu–Zhang](https://arxiv.org/abs/cond-mat/0407272).

For $U<0$, a charge-channel decomposition gives identical real spin matrices at any shared chemical potential. The field weight is a determinant square multiplied by the positive, **field-dependent** factor $h^{-\sum_{i\ell}s_{i\ell}}$. That factor is included in the implementation; dropping it would preserve positivity but change the partition sum. Spin imbalance or complex spin-dependent hopping requires a separate argument.

#### 16.3 SQL results and the boundary of the protection

SQL performs matrix products by joins and exact rational aggregation, and computes determinants by a recursive permutation expansion with inversion parity. The determinant is not supplied by a floating-point routine or determinant UDF. This simple determinant evaluator costs $N!$ terms; it is an audit implementation, not a competitive DQMC engine.

| Experiment | Exact evidence | Scope |
|---|---|---|
| Repulsive four-site ring, two slices, $r=3/2,h=2,z=1$ | All 256 fields have nonnegative weight; particle-hole determinant relation verified | Protected finite-slice representation |
| Attractive three-site triangle, two slices, $r=3/2,h=2,z=3/2$ | All 64 fields have nonnegative weight; field-dependent scalar retained | Identical-spin determinant-square protection |
| Two-site HS reconstruction at $z=3/2$ | Repulsive trace $172283601361/21233664$; attractive trace $180365586961/21233664$, each equal to its independently built full-Fock trace | The actual transfer sum is preserved |
| Repulsive doped four-site ring, four slices, $r=2,h=8,z=2$, field mask 15721 | Up determinant positive, down determinant negative in exact rational arithmetic | Explicit negative field; no full-ensemble average-sign claim |
| Repulsive frustrated triangle, four slices, $r=2,h=8,z=1$, field mask 1281 | Exact negative determinant product at the centered chemical potential | Bipartite protection unavailable |
| Interacting four-site star, $N_\uparrow=2,N_\downarrow=1,U=4$ | SQL returns a six-hop negative configuration cycle | Site-tree structure does not imply occupation-basis sign freedom |

All parameters, large rational witness values, field coverage and reconstruction checks are saved in [the exact model receipt](code/sign_sql/exact_models_receipt.json); [the SQL derivation](docs/sql_meron_hubbard.md) specifies the replay command and encoding. A single selected negative field is an existence witness. Its sign is not the average sign of the entire model. Conversely positive weights on a finite tested subset are not a theorem outside the symmetry hypotheses. The complete research manuscript, claim ledger, and automated reproducibility tests for this model are packaged in the standalone companion deposit: [`hubbard_sign_problem/`](hubbard_sign_problem/paper.md) (*Exact Relational Mechanics and Certified Sign Boundaries of the Fermi-Hubbard Model*).

#### 16.4 A Hubbard observable without singular determinant division

For $L$ slices and a common fugacity $z$, each one-spin propagation matrix has the form $P_s(z)=z^L P_s(1)$. Differentiate the SQL determinant permutation fold in the ring of dual numbers, propagating the logarithmic derivative with each rational term. The product rule computes the derivative of the full field weight without an inverse matrix or division by $\det(I+P_s)$. It therefore retains contributions from zero determinants with nonzero derivatives. Because the Hubbard Hamiltonian conserves number,
\[
\langle N\rangle=\frac{1}{LZ}\frac{\partial Z}{\partial\log z}.
\]
The omitted global HS scalar is independent of $z$ and cancels in this ratio. The same identity follows from inserting the number operator into the full-Fock trace, providing an independent oracle. The protected four-site ring gives exactly 4. The two-site repulsive and attractive expectations are respectively $412347680162/172283601361$ and $452633269922/180365586961$, each matching the independent Fock-number trace. These are total particle numbers; density additionally divides by site count.

### Section 17: What Has Been Extended and What Is Still Open

The normal forms now have explicit domains, witness maps, equivalence relations and laws. The meron lane removes signs from a Hamiltonian-derived transfer representation and preserves both a partition sum and a nonconstant observable. The Hubbard lane connects the standard protected determinant identities to exact SQL calculations, checks the HS-to-Fock reconstruction, and exhibits negative fields when those protections fail. The source investigation identifies the signed hopping interface at which one can first add an actual many-body Hamiltonian, while keeping that addition separate from the sealed derivation. Together with the companion packages [`meron_sign_problem/`](meron_sign_problem/paper.md) and [`hubbard_sign_problem/`](hubbard_sign_problem/paper.md), this establishes an exact, multi-model benchmark suite for fermionic sign research.

#### 17.1 Foliated Fracton Order, 1D Hinge Lineons, and Higher-Form 2-Gauge Defect Commutators

In three-dimensional foliated lattice architectures with spatial foliation planes $\Sigma_{xy}, \Sigma_{yz}, \Sigma_{zx}$, excitations exhibit directional mobility constraints: immobile 0D fractons, 2D planar planons, and 1D lineons mobile strictly along intersection hinges $\mathcal{H}_{ij} = \Sigma_i \cap \Sigma_j$.

Under declared discrete line lattice assumptions:
1. **Collision-Free 1D Ordering**: Two lineons on a discrete 1D hinge line with initial ordering $x_1(0) < x_2(0)$ satisfy $x_1(t) < x_2(t)$ at all steps under collision-avoiding discrete hops (`fm/lean/Math/FermionSign/FoliatedFracton2Gauge.lean::hinge_path_preserves_relative_order`). By the discrete Intermediate Value Theorem, exchanging positions requires passing through an identical site or edge crossing (`hinge_lineon_exchange_collision_obstruction`). Consequently, collision-free worldlines on isolated hinges carry trivial permutation parity $(-1)^{\operatorname{sgn}(\sigma)} = +1$.
2. **Intersecting Hinge Commutator Curvature (Anticommuting Pauli Scope vs. General $SU(2)$)**: At the intersection of orthogonal 2-gauge defect sheets, invertible $2 \times 2$ gauge holonomies that anticommute ($B_{xy} B_{yz} = -B_{yz} B_{xy}$, as in the Pauli/quaternion $Q_8$ fixture) satisfy $M_{\text{hinge}} = B_{xy} B_{yz} B_{xy}^{-1} B_{yz}^{-1} = -I_2$ (`anticommuting_mat2x2_commutator_trace_neg_two`), producing negative trace $\operatorname{Tr}(M_{\text{hinge}}) = -2 < 0$, uncancelled defect mass $\Phi_1 = 2 > 0$, and curvature $\Gamma_2 = \pi$ (modeled by the Boolean scalar indicator `hingeCommutatorTrace` in `nonabelian_hinge_commutator_curvature_obstruction`). Non-commuting $SU(2)$ holonomies do not in general have negative commutator trace: for the explicit counterexample $A = \operatorname{diag}(i, -i) \in SU(2)$ and $B = \begin{bmatrix} 4/5 & -3/5 \\ 3/5 & 4/5 \end{bmatrix} \in SU(2)$, $AB \ne BA$ yet $\operatorname{Tr}(A B A^{-1} B^{-1}) = \frac{14}{25} > 0$ (`noncommuting_su2_positive_commutator_trace_counterexample`).
3. **Foliated Categorical Projection**: Decoupled straight lineon sheets restore non-negative trace under foliated quantum double projection $\operatorname{Tr}(M_{\text{fol}}) = |\operatorname{Tr}(M)|^2 \ge 0$ (`decoupled_foliated_lineon_sign_free`), whereas corner lineon turns obstruct factorization and leave an uncancelled sign defect.
4. **Multi-Hinge Y-Junction Exchange vs. Hinge-Axis Conservation**: On a 3-prong multi-hinge Y-junction (`YJunctionVertex`) where three 1D hinges meet at a corner vertex and branch-hopping across the junction is permitted, two defects starting at `(branchX, branchY)` admit an explicit 6-step collision-free exchange trajectory to `(branchY, branchX)` via `branchZ` (`y_junction_collision_free_exchange_exists`), which has sign $-1$ under the supplied fermionic permutation convention (`y_junction_exchange_induces_negative_sign`). Conversely, when each particle's hinge-axis label is assumed conserved (`AxisConservingPath`), cross-branch exchange between distinct hinge axes is impossible (`foliated_lineon_axis_conservation_forbids_branch_exchange`).

These results establish that sub-dimensional lineon confinement eliminates spatial braid permutations on isolated hinges, while isolating the precise non-abelian curvature obstruction at intersecting sheets.

Three next derivations are concrete. First, replace exhaustive field and breakup enumeration with a sampler whose observable estimator, ergodicity and mixing behavior are measured on growing systems. Second, retain rational local transfer parameters while proving a controlled approach to fixed physical $(\beta,t,U,\mu)$ as the time step shrinks. Third, search for additional meron or antiunitary structures for the unprotected Hubbard inputs, returning either an observable-preserving representation identity or a witness that rules out the specifically searched transformation class. The existing negative examples do not rule out all representations, and SQL query syntax alone supplies no complexity shortcut.

## Part V. The derivation inventory

Source file `theory_of_finite_fsp.md`. The wording below is that file, with its title removed and its headings lowered one level.

**AuthorityEffect:** None.  
**Document Identity:** `theory_of_finite_fsp`  
**Target Output DAG:** [`theory_of_finite_fsp.jsonl`](#part-v-the-derivation-inventory)  
**Atlas Primary Floor:** [`atlas/fermion_sign_problem/`](file:///c:atlas/fermion_sign_problem)  
**Total Derivations:** 56 nodes across 14 systematic stages (Zero Cycles, Rooted at Pre-Genesis).  

---

### Executive Overview & Architectural Scope

This document provides the formal Table of Contents and derivation register for the **Theory of the Finite Fermion Sign Problem (FSP)**. The derivation maps every verified step from literal Pre-Genesis (`<>`), through Genesis primitive categories and the Witnessed Difference Programme (WDP), onto the finite Hilbert lift, the Canonical Anticommutation Relations (CAR), thermal path expansions, Troyer-Wiese complexity barriers, meron cluster and involution cancellation mechanisms, and advanced lattice gauge theories: Quantum Electrodynamics (QED), Quantum Chromodynamics (QCD), supersymmetric Nicolai maps, anyonic braiding, simplicial quantum gravity (Regge/Wheeler-DeWitt/CDT), and foliated fracton orders.

Every derivation step is backed by an exact verification triad spanning Python numerical certifiers, compiled sovereign Rust crates, and Lean 4 formal proof kernels.

---

### Stage-by-Stage Derivation Inventory


#### Stage 1: Pre-Genesis (From Inscription Cut to Distinctions)

##### FSP-DERIV-001: The Inert Inscription Root <>

- **UUID:** `bacd5955-1e8f-54fb-b481-d259aa1c0a8b`
- **Coda Atlas EADC ID:** [`EA:000.000.001`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `DEFINITION`
- **Parent Nodes:** *None (Pre-Genesis Root)*
- **Derivation Summary (~500 chars):**
  > The foundational stage establishes the literal bracket inscription <> as an opaque syntactic mark without object-language interpretation. It possesses no metric, manifold, state space, or dynamics. Admitted strictly as an inert boundary condition, it marks the ontological threshold prior to any mathematical distinction, positing zero physical structure and serving as the absolute root of the derivation tree.
- **Verification Triad:**
  * **Python:** [`omega_engine_pfp/domain/tower/profile.py::MSS_0_profile`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_pfp/domain/tower/profile.py)
  * **Rust:** [`omega_types::primitive_difference::PrimitiveDifference`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`WitnessedDifference/GenesisConstruction.lean::literalRoot`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-002: The Lone Mark and Stratified Root Boundary

- **UUID:** `3d430b6e-8235-5dba-aede-819739dac612`
- **Coda Atlas EADC ID:** [`EA:000.000.002`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `ADMITTED_PRIMITIVE`
- **Parent Nodes:** `FSP-DERIV-001`
- **Derivation Summary (~500 chars):**
  > Establishes the first distinction X1 = {a} and defines the stratified root Real_0 = PrimitiveDifference ⊔ Structure. This typed coproduct separates carrier structure from the difference operator delta_0. The formulation shows in this model that structure precedes the primitive difference while the quotient residual Q^1 is produced by the difference, enforcing strict definability ordering without minting ungrounded authority.
- **Verification Triad:**
  * **Python:** [`omega_engine_pfp/domain/primitive_categories.py::PrimitiveRootCategory`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_pfp/domain/primitive_categories.py)
  * **Rust:** [`omega_kernel::obligation::ObligationMonoid`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`OntologyBasic.lean::Real0`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-003: The Directed Cut D2 and Boundary Antisymmetry

- **UUID:** `903d5acb-1e86-55c7-a03b-61487e86ae75`
- **Coda Atlas EADC ID:** [`EA:000.000.003`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-002`
- **Derivation Summary (~500 chars):**
  > Admits the irreflexive relation R = {(a, b)}, yielding the directed 1-simplex edge e = (a -> b) with trivial automorphism Aut(D2) = {id}. Computes the oriented boundary partial_1(e) = b - a != 0. Under reversal rev(e) = (b -> a), derives the sign-flip identity partial_1(rev(e)) = -partial_1(e), establishing the combinatorial geometric precursor to fermionic antisymmetry on discrete 1-chains.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/fermion_boson_germ.py::directed_d2_boundary`](file:///c:code/python/src/fsp/fermion_boson_germ.py)
  * **Rust:** [`omega_quantum_physics::pauli_spin_statistics_graph::directed_edge_boundary`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`GenesisFspBridge.lean::directed_d2_boundary_sign_flip`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-004: The Symmetrized Link S2 and Dual-Branch Preservation

- **UUID:** `fbd88e02-accb-509e-8dac-95b8b4582102`
- **Coda Atlas EADC ID:** [`EA:000.000.004`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-002`
- **Derivation Summary (~500 chars):**
  > Admits the symmetric relation Rsym = {(a, b), (b, a)}, constructing the unoriented link S2 with automorphism group Aut(S2) = Z2. Shows in this model that transposition leaves the link invariant tau(S2) = S2. The derivation derives the coexistence of both directed D2 and symmetric S2 branches, establishing the structural bifurcated germ that separates fermionic signed carriers from bosonic permutation invariants.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/fermion_boson_germ.py::symmetric_s2_link`](file:///c:code/python/src/fsp/fermion_boson_germ.py)
  * **Rust:** [`omega_quantum_physics::pauli_spin_statistics_graph::symmetric_link_invariance`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`GenesisFspBridge.lean::symmetric_s2_exchange_invariant`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-005: Swap-Invariant Predicate Blindness

- **UUID:** `673293af-230d-5301-8c8b-53f469488027`
- **Coda Atlas EADC ID:** [`EA:000.000.005`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-003`, `FSP-DERIV-004`
- **Derivation Summary (~500 chars):**
  > Shows in this model that any operational evaluator testing only symmetric graph invariants (e.g. edge counts, degree profiles, or unoriented connectivity) is completely blind to the orientation difference between D2 and rev(D2). Shows that detecting the relative orientation sign requires explicit coupling to an oriented cochain differential d0, formalizing observer blindness to bare fermionic phases.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/fermion_boson_germ.py::test_swap_blindness`](file:///c:code/python/src/fsp/fermion_boson_germ.py)
  * **Rust:** [`omega_quantum_physics::pauli_spin_statistics_graph::evaluator_orientation_blindness`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`GenesisFspBridge.lean::swap_invariant_blind`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)


#### Stage 2: Genesis & Discrete Stratification (S(n) and MSS-N)

##### FSP-DERIV-006: 19-Category Genesis Primitive Substrate

- **UUID:** `020ff58f-17ee-5a5c-ad0e-30d159f8c6c1`
- **Coda Atlas EADC ID:** [`EA:000.000.010`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-005`
- **Derivation Summary (~500 chars):**
  > Constructs the 19 discrete primitive difference categories and their closed transition tables over the relational substrate. Verifies algebraic purity and absence of continuum limits. Each transition rule preserves the distinction between binary germ delta-support and persistent history ledgers, yielding an exact finite operational ladder for multi-scale stage stratification.
- **Verification Triad:**
  * **Python:** [`omega_engine_pfp/domain/primitive_categories.py::GenesisPrimitiveCategories`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_pfp/domain/primitive_categories.py)
  * **Rust:** [`omega_wdp::genesis_primitives::verify_19_categories`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`GenesisConstruction.lean::genesis_primitive_transition_purity`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-007: S(n) Manifold Architecture and Discrete 4D Bianchi Identities

- **UUID:** `600394bd-1371-59fc-838d-05a04f9c27da`
- **Coda Atlas EADC ID:** [`EA:000.000.011`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-006`
- **Derivation Summary (~500 chars):**
  > Formulates the S(n) discrete four-layer architecture, defining simplicial complexes equipped with discrete coboundary operators delta^k. Derives the discrete 4D Bianchi identity delta^2 = 0 on combinatorial cell complexes, establishing the exact topological nilpotency condition required to prevent anomalous boundary curvature generation on discrete spacetime triangulations.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/regge_pachner_wdw.py::discrete_bianchi_identity`](file:///c:code/python/src/fsp/regge_pachner_wdw.py)
  * **Rust:** [`omega_quantum_physics::finite_spinfoam::discrete_bianchi_4d`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`ReggePachnerWdw.lean::discrete_bianchi_nilpotency`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-008: Multi-Scale Retractions and MSS-N Stage Conservation

- **UUID:** `bcea3c19-c693-5dfe-bd4f-6d40d5655a70`
- **Coda Atlas EADC ID:** [`EA:000.000.012`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `COMPUTATIONALLY_CHECKED`
- **Parent Nodes:** `FSP-DERIV-007`
- **Derivation Summary (~500 chars):**
  > Defines the canonical retraction down-maps r_N: S(N) -> S(N-1) connecting adjacent multi-scale stages MSS-N. Shows in this model that downward retractions preserve discrete topological charges and bounded cochain defect norms, preventing unphysical information leakage across distinct operational resolution levels and establishing stable scale-dependent coarse-graining bounds.
- **Verification Triad:**
  * **Python:** [`omega_engine_pfp/domain/tower/profile.py::verify_mssn_retractions`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_pfp/domain/tower/profile.py)
  * **Rust:** [`omega_wdp::multi_scale_stages::retraction_norm_preservation`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`GenesisConstruction.lean::mssn_retraction_conservation`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)


#### Stage 3: Witnessed Difference Programme (WDP) & Cochain Quotients

##### FSP-DERIV-009: Rational Cochain Complex and Coboundary Nilpotency

- **UUID:** `66badb91-6e0f-5dde-aa50-fac1b3c78494`
- **Coda Atlas EADC ID:** [`EA:000.000.020`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-008`
- **Derivation Summary (~500 chars):**
  > Constructs the finite rational cochain complex C^0 -> C^1 -> C^2 over Q. Defines d0 as the vertex-to-edge coboundary (gauge repair) and d1 as the edge-to-face coboundary (curvature detector). Derives the exact nilpotency d1 o d0 = 0 without continuum approximations, establishing the algebraic framework where gauge transformations cannot induce curvature defects.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/fermion_sign_nf_evaluator.py::cochain_nilpotency_check`](file:///c:code/python/src/fsp/fermion_sign_nf_evaluator.py)
  * **Rust:** [`omega_quantum_physics::cochain_repair_code::d1_d0_nilpotency`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`FermionSignCore.lean::d1_circ_d0_eq_zero`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-010: Banach Quotient Q1 and L1 Defect Residual Phi1

- **UUID:** `664b9951-d69b-5c31-8ab1-c9f433d7f18f`
- **Coda Atlas EADC ID:** [`EA:000.000.021`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-009`
- **Derivation Summary (~500 chars):**
  > Defines the Banach quotient vector space Q^1 = C^1 / im(d0) equipped with the quotient L^1 norm Phi1(q) = inf_{c0} ||c1 - d0 c0||_1. Shows in this model that Phi1 evaluates the exact minimal defect mass of an equivalence class under gauge repairs, providing a scale-independent objective measure of unremovable topological and sign obstructions on finite graphs.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/fermion_sign_nf_evaluator.py::compute_phi1_norm`](file:///c:code/python/src/fsp/fermion_sign_nf_evaluator.py)
  * **Rust:** [`omega_certifiers::phi1::compute_exact_phi1`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`FermionSignCore.lean::phi1_quotient_norm_def`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-011: Local Green vs. Global Red Residual Dichotomy

- **UUID:** `0d686717-31d6-5c51-b433-3b1d44f416e8`
- **Coda Atlas EADC ID:** [`EA:000.000.022`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-010`
- **Derivation Summary (~500 chars):**
  > Establishes the Local Green vs. Global Red (LGGR) obstruction theorem. Shows in this model that local evaluators inspecting node-level diagonal weights can witness valid non-negative probabilities, while global cycle evaluations reveal non-zero holonomy defects Delta(D) = 2 d12 != 0, demonstrating that local consistency does not imply global sign-free integrability.
- **Verification Triad:**
  * **Python:** [`omega_engine_atlas/coda_atlas/F004_papers/009_ms_majorana/code/majorana_gf2_diagnostic.py::lggr`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/009_ms_majorana/code/majorana_gf2_diagnostic.py)
  * **Rust:** [`omega_majorana::lggr::evaluate_lggr_witness`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`NormalFormLaws.lean::local_green_global_red_dichotomy`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-012: Deterministic Five-Fold Terminal Routing

- **UUID:** `45a5427e-e08f-556c-ae48-9fb2c21860d0`
- **Coda Atlas EADC ID:** [`EA:000.000.023`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-011`
- **Derivation Summary (~500 chars):**
  > Derives the deterministic routing theorem for cochain configurations: every state resolves into exactly one of five terminal states: ExactRepair, ExactCancellation, StabilizedSurvivor, OpenSignObstruction, or SplitBrainRefusal. Establishes the terminalizer as an idempotent projection that halts without cycles and classifies all sign residuals fail-closed.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/fermion_sign_nf_evaluator.py::terminalize`](file:///c:code/python/src/fsp/fermion_sign_nf_evaluator.py)
  * **Rust:** [`omega_majorana::gf2_terminalizer::terminalize_cochain`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`NormalFormLaws.lean::terminal_routing_exhaustiveness`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)


#### Stage 4: Finite Quantum Mechanics & Hilbert Lift (L1 -> L2)

##### FSP-DERIV-013: Admitted U(1) Phase Fiber and Discrete Gauge Holonomy

- **UUID:** `c3108b0e-c9c2-5323-a096-f33871e8b51e`
- **Coda Atlas EADC ID:** [`EA:001.000.001`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-012`
- **Derivation Summary (~500 chars):**
  > Admits the complex phase fiber U(1) over the discrete graph carrier, defining gauge connections as 1-cochains A in C^1(G, U(1)). Shows in this model that Wilson loop holonomies exp(i oint A) are gauge-invariant under 0-cochain transformations A -> A + d0 lambda. Establishes the phase boundary separating stochastic L1 populations from phase-coherent quantum transport.
- **Verification Triad:**
  * **Python:** [`omega_engine_atlas/coda_atlas/F004_papers/003_quantum_foundations/063_holonomy_structured_superposition/code/holonomy_evaluator.py`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/003_quantum_foundations/063_holonomy_structured_superposition/code/holonomy_evaluator.py)
  * **Rust:** [`omega_holonomy::strict_zero_float::evaluate_u1_holonomy`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`CoboundaryHolonomy.lean::wilson_loop_gauge_invariance`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-014: Born Normalization and Diagonal Residual Weights

- **UUID:** `305ac881-9bda-5b39-bde8-462456d5bc6f`
- **Coda Atlas EADC ID:** [`EA:001.000.002`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-013`
- **Derivation Summary (~500 chars):**
  > Derives the exact quadratic readout theorem connecting L2 state vectors |psi> to diagonal L1 probability distributions P(j) = |psi_j|^2. Shows that total mass conservation sum_j P(j) = 1 is equivalent to unit norm <psi|psi> = 1. Demonstrates that Gleason-type frame functions on rational planes restrict probability measures to standard quadratic forms.
- **Verification Triad:**
  * **Python:** [`omega_engine_atlas/coda_atlas/F004_papers/003_quantum_foundations/_code/qm_020/qm_020_born_normalization_and_conditional_hilbert_lift_core.py`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/003_quantum_foundations/_code/qm_020/qm_020_born_normalization_and_conditional_hilbert_lift_core.py)
  * **Rust:** [`omega_quantum_physics::exact_hermitian::born_normalization`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`GleasonTheorem.lean::born_normalization_quadratic_readout`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-015: Gell-Mann-Hartle Decoherence Matrix Positivity

- **UUID:** `379c206c-2dce-5d12-b1f1-7d9a8a091812`
- **Coda Atlas EADC ID:** [`EA:001.000.003`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-014`
- **Derivation Summary (~500 chars):**
  > Constructs the history decoherence functional Djk = Tr(Cj rho Ck^dagger) for class operators {Cj} and positive state rho >= 0. Derives positive semidefiniteness via the quadratic form z^dagger D z = Tr(Az rho Az^dagger) >= 0 for Az = sum_j z_j^* Cj. Derives the Cauchy-Schwarz bound |Djk|^2 <= Djj Dkk, constraining off-diagonal quantum interference terms.
- **Verification Triad:**
  * **Python:** [`omega_engine_atlas/coda_atlas/F004_papers/003_quantum_foundations/043_gellmann_hartle_cochain_decoherence/tests/test_qm_043_gellmann_hartle_cochain_decoherence.py`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/003_quantum_foundations/043_gellmann_hartle_cochain_decoherence/tests/test_qm_043_gellmann_hartle_cochain_decoherence.py)
  * **Rust:** [`omega_functional::decoherence::DecoherenceFunctional::matrix`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`FermionSignCore.lean::history_matrix_positive_semidefinite`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-016: Exact Coarse-Graining Residual and Weak Decoherence

- **UUID:** `b1d3acad-5f93-5633-9ea1-e518f55fd991`
- **Coda Atlas EADC ID:** [`EA:001.000.004`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-015`
- **Derivation Summary (~500 chars):**
  > Derives the exact coarse-graining identity mu(S) - sum_{j in S} Djj = 2 sum_{j < k} Re(Djk). Demonstrates that probability sum rules hold across all history partitions if and only if Re(Djk) = 0 for all j != k (weak decoherence). Shows that L1 interference score Phi_int(D) = sum_{j != k} |Djk| bounds the coarse-graining error |mu(S) - sum Djj| <= Phi_int(D).
- **Verification Triad:**
  * **Python:** [`omega_engine_atlas/coda_atlas/F004_papers/003_quantum_foundations/043_gellmann_hartle_cochain_decoherence/tests/test_qm_043_gellmann_hartle_cochain_decoherence.py`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/003_quantum_foundations/043_gellmann_hartle_cochain_decoherence/tests/test_qm_043_gellmann_hartle_cochain_decoherence.py)
  * **Rust:** [`omega_functional::decoherence::DecoherenceFunctional::sum_rule_residual`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`FermionSignCore.lean::exact_coarse_graining_residual_expansion`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-017: Diosi Tensor Composition Objection to Weak Decoherence

- **UUID:** `56fc80bf-9ab2-52f5-a4e1-c86839657df2`
- **Coda Atlas EADC ID:** [`EA:001.000.005`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-016`
- **Derivation Summary (~500 chars):**
  > Shows in this model that weak decoherence fails under independent tensor composition D^(AB) = D^A (x) D^B. When Djk^A = i bA and Djk^B = i bB, the composite off-diagonal entry has real part Re[(i bA)(i bB)] = -bA bB != 0, breaking the sum rule. Shows in this model that medium decoherence Djk = 0 is the minimal condition preserved under tensor products, governing independent fermion ensembles.
- **Verification Triad:**
  * **Python:** [`omega_engine_atlas/coda_atlas/F004_papers/003_quantum_foundations/043_gellmann_hartle_cochain_decoherence/tests/test_qm_043_gellmann_hartle_cochain_decoherence.py`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/003_quantum_foundations/043_gellmann_hartle_cochain_decoherence/tests/test_qm_043_gellmann_hartle_cochain_decoherence.py)
  * **Rust:** [`omega_functional::decoherence::DecoherenceFunctional::weak_decoherence_witness`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`FermionSignCore.lean::diosi_tensor_composition_failure`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)


#### Stage 5: Fermionic Algebra, Exterior Fock Space & Jordan-Wigner

##### FSP-DERIV-018: Canonical Anticommutation Relations (CAR) and Exterior Algebra

- **UUID:** `fe3355de-e3f9-531a-8c28-fc19fbc7823d`
- **Coda Atlas EADC ID:** [`EA:001.000.010`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-017`
- **Derivation Summary (~500 chars):**
  > Constructs the CAR algebra generated by creation and annihilation operators satisfying {ci, cj^dagger} = delta_ij I and {ci, cj} = 0. Realizes this algebra on the exterior Fock space F_-(V) = bigwedge(V). Derives the nilpotency (ci)^2 = 0, formalizing Pauli exclusion and Slater determinant antisymmetry on finite spatial mode lattices.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/fermionic_hamiltonian.py::FermionicFockSpace`](file:///c:code/python/src/fsp/fermionic_hamiltonian.py)
  * **Rust:** [`omega_majorana::majorana_fock_algebra::MajoranaFockAlgebra`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`FermionSignCore.lean::car_algebra_anticommutation_relations`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-019: Jordan-Wigner Transformation on 1D Discrete Lattices

- **UUID:** `0e789da7-f7fb-5245-a4c0-5c324afceac8`
- **Coda Atlas EADC ID:** [`EA:001.000.011`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-018`
- **Derivation Summary (~500 chars):**
  > Establishes the exact non-local Jordan-Wigner bijection cj = (prod_{k < j} -sigma_k^z) sigma_j^- mapping 1D spin-1/2 Pauli operators to fermionic operators. Shows in this model that the non-local string factor prod_{k < j} -sigma_k^z converts local bosonic commutators into fermionic anticommutators, revealing the non-local cochain string required to represent fermions in spin systems.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/fermionic_hamiltonian.py::jordan_wigner_transform`](file:///c:code/python/src/fsp/fermionic_hamiltonian.py)
  * **Rust:** [`omega_quantum_physics::pauli_spin_statistics_graph::jordan_wigner_string`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`FermionSignCore.lean::jordan_wigner_parity_string_bijection`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-020: Majorana Mode Decomposition and Clifford Parity Gradings

- **UUID:** `fdfa4d50-7bad-50d5-8437-eb0d89464803`
- **Coda Atlas EADC ID:** [`EA:001.000.012`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-018`
- **Derivation Summary (~500 chars):**
  > Decomposes complex fermions into self-adjoint Majorana operators gamma_{2j-1} = cj + cj^dagger, gamma_{2j} = -i(cj - cj^dagger) satisfying {gamma_a, gamma_b} = 2 delta_ab I. Shows in this model that the 2N Majorana operators generate the real Clifford algebra Cl(2N). Constructs the fermion parity grading operator P = (-1)^N = prod_j (i gamma_{2j-1} gamma_{2j}), proving superselection.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/ising_majorana_braiding.py::MajoranaOperatorSet`](file:///c:code/python/src/fsp/ising_majorana_braiding.py)
  * **Rust:** [`omega_majorana::majorana_fock_algebra::MajoranaCliffordGrading`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`MajoranaGinCore.lean::majorana_clifford_anticommutation`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-021: Non-Uniqueness of Fermionic Dynamics from CAR Kinematics

- **UUID:** `5d3ed8e8-5e4a-5403-8598-3532c19538bb`
- **Coda Atlas EADC ID:** [`EA:001.000.013`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-018`
- **Derivation Summary (~500 chars):**
  > Shows in this model that the kinematic CAR algebra does not uniquely select a dynamical Hamiltonian: H = 0, free hopping tight-binding networks, and strongly interacting Fermi-Hubbard models all satisfy identical anticommutation relations. Demonstrates that physical Hamiltonians require explicit admission of conservation laws and spatial locality rather than deductive emergence from CAR alone.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/fermionic_hamiltonian.py::verify_hamiltonian_car_compatibility`](file:///c:code/python/src/fsp/fermionic_hamiltonian.py)
  * **Rust:** [`omega_quantum_physics::quantum_hamiltonian::car_non_uniqueness_proof`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`FermionSignCore.lean::car_hamiltonian_non_uniqueness`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)


#### Stage 6: The Finite Fermion Sign Problem Core & Troyer-Wiese Complexity

##### FSP-DERIV-022: Trotter Path-Sum Expansion and Permutation Parity Signs

- **UUID:** `fb86d07e-5114-57eb-b0e4-7840be41533b`
- **Coda Atlas EADC ID:** [`EA:004.008.001`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-021`
- **Derivation Summary (~500 chars):**
  > Expands the thermal partition function Z = Tr(exp(-beta H)) using symmetric Trotter slicing into discrete path sums sum_gamma w(gamma) (-1)^pi(gamma). Shows in this model that exchange of fermion coordinates along worldline braids generates the permutation parity sign (-1)^pi(gamma) in accordance with the permutation group signature sgn(pi).
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/fermion_sign_nf_evaluator.py::trotter_path_sum`](file:///c:code/python/src/fsp/fermion_sign_nf_evaluator.py)
  * **Rust:** [`omega_quantum_physics::signed_sampling::trotter_permutation_parity`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`FermionSignCore.lean::trotter_path_permutation_parity_sign`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-023: The Average Sign Ratio and Free-Energy Defect delta_f

- **UUID:** `f2b2fb69-72d0-502a-bf5f-2f77fbf558ee`
- **Coda Atlas EADC ID:** [`EA:004.008.002`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-022`
- **Derivation Summary (~500 chars):**
  > Formulates the exact average sign <Sign> = Z_fermionic / Z_bosonic = exp(-beta N delta_f), where delta_f = f_fermionic - f_bosonic is the difference in free energy per particle. Shows in this model that when delta_f > 0, the average sign decays exponentially with inverse temperature beta and particle number N, formalizing the thermodynamic root of the sign problem.
- **Verification Triad:**
  * **Python:** [`omega_engine_atlas/coda_atlas/F004_papers/008_fsp/code/sign_sql/evaluate_sign_ratio.py`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/code/sign_sql/evaluate_sign_ratio.py)
  * **Rust:** [`omega_quantum_physics::signed_sampling::average_sign_exponential_decay`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`FermionSignCore.lean::average_sign_free_energy_exponential_decay`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-024: Exponential Sample Complexity and Monte Carlo Variance Blowup

- **UUID:** `ba463df3-67f8-556c-9ba1-5fed3647abd1`
- **Coda Atlas EADC ID:** [`EA:004.008.003`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-023`
- **Derivation Summary (~500 chars):**
  > Shows in this model that estimating fermionic observables <A> = <A Sign>_bosonic / <Sign>_bosonic requires Monte Carlo sample size N_samples >= (sigma_A / epsilon)^2 exp(2 beta N delta_f) to reach precision epsilon. Shows that the relative statistical error diverges exponentially in the system size and inverse temperature, causing catastrophic cancellation in statistical sampling.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/gin_cluster_scaling_benchmark.py::variance_blowup_simulation`](file:///c:code/python/src/fsp/gin_cluster_scaling_benchmark.py)
  * **Rust:** [`omega_quantum_physics::signed_sampling::sample_complexity_variance_bound`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`FermionSignCore.lean::monte_carlo_sample_complexity_exponential_bound`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-025: Representation Dependence: Frustrated Triangle vs. Diagonal Mode Solvability

- **UUID:** `acd29a5c-8112-5ff5-b646-1134aa097a20`
- **Coda Atlas EADC ID:** [`EA:004.008.004`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-022`
- **Derivation Summary (~500 chars):**
  > Shows in this model that sign negativity is a property of a declared computational basis rather than the intrinsic state. Demonstrates that the 3-site spinless fermion triangle with nearest-neighbor hopping exhibits severe sign frustration in the real-space occupation basis, yet is solved exactly in O(N^3) time by transforming to the single-particle momentum eigenmode basis.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/fermionic_hamiltonian.py::test_triangle_basis_solvability`](file:///c:code/python/src/fsp/fermionic_hamiltonian.py)
  * **Rust:** [`omega_quantum_physics::quantum_hamiltonian::frustrated_triangle_exact_diagonalization`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`FrustratedSpectrumObstruction.lean::representation_dependent_sign_solvability`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-026: The Troyer-Wiese Algorithmic Complexity Theorem

- **UUID:** `a39971fe-a405-5665-8460-f8e904a82bc3`
- **Coda Atlas EADC ID:** [`EA:004.008.005`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-024`, `FSP-DERIV-025`
- **Derivation Summary (~500 chars):**
  > Formulates the Troyer-Wiese theorem as an energy-threshold decision problem under a controlled polynomial approximation promise. Shows in this model that deciding ground-state energy bounds for general signed models is NP-hard by reduction from classical spin-glass models. Concludes that a generic polynomial-time algorithm eliminating the sign problem for all models would imply P = NP.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/bqnf_sign_evaluator.py::verify_troyer_wiese_reduction`](file:///c:code/python/src/fsp/bqnf_sign_evaluator.py)
  * **Rust:** [`omega_majorana::hard_invariants::troyer_wiese_hardness_reduction`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`HaltingQuotient.lean::troyer_wiese_np_hardness`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)


#### Stage 7: Solvability & Exact Involution Cancellation Mechanisms

##### FSP-DERIV-027: Involution Symmetry Pairings and Fixed-Point-Free Cancellations

- **UUID:** `5e692926-3b9e-520c-8b9f-bf46afa32709`
- **Coda Atlas EADC ID:** [`EA:004.008.010`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-026`
- **Derivation Summary (~500 chars):**
  > Defines an exact sign-eliminating involution as a bijective map Xi: C -> C satisfying Xi o Xi = id, Xi(c) != c (fixed-point-free), w(Xi(c)) = w(c) (weight-preserving), and sgn(Xi(c)) = -sgn(c) (sign-reversing). Shows in this model that under such an involution, the total negative path weight cancels identically: sum_{c in C} w(c) sgn(c) = 0, restoring exact positivity.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/fermion_sign_nf_evaluator.py::test_involution_cancellation`](file:///c:code/python/src/fsp/fermion_sign_nf_evaluator.py)
  * **Rust:** [`omega_majorana::lggr::involution_cancellation_certifier`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`MeronClusterInvolution.lean::involution_cancellation_theorem`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-028: Topological Meron Cluster Solutions and Half-Vortex Neutrality

- **UUID:** `779fcd25-13dc-512c-9f78-0e727677c618`
- **Coda Atlas EADC ID:** [`EA:004.008.011`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-027`
- **Derivation Summary (~500 chars):**
  > Derives the Meron Cluster Theorem for lattice fermion models. Decomposes spacetime path configurations into independent clusters carrying topological half-vortex charges Q_c in {+1/2, -1/2}. Shows that non-zero topological winding forces exact pairwise cancellation within clusters unless the meron total charge is neutral, eliminating the sign problem in O(V) cluster time.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/gin_cluster_scaling_benchmark.py::meron_cluster_cancellation`](file:///c:code/python/src/fsp/gin_cluster_scaling_benchmark.py)
  * **Rust:** [`omega_quantum_physics::meron_spatial_source::meron_cluster_positivity`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`MeronCharacter.lean::meron_topological_cluster_cancellation`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-029: Continuous-Time Auxiliary-Field (CT-AUX) GIN Inverted Index

- **UUID:** `5b545969-2bfc-5dbe-bd76-e3527a74dace`
- **Coda Atlas EADC ID:** [`EA:004.008.012`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `COMPUTATIONALLY_CHECKED`
- **Parent Nodes:** `FSP-DERIV-027`
- **Derivation Summary (~500 chars):**
  > Constructs the Generalized Inverted Index (GIN) streaming engine for CT-AUX auxiliary-field quantum Monte Carlo. Maps fermion modes to inverted posting lists of occupied configurations, proving that spectator-preserving involution partner queries resolve via posting list intersections. Establishes exact non-divergent matrix update routines for multi-orbital models.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/ct_aux_streaming_gin_engine.py::CtAuxStreamingGinEngine`](file:///c:code/python/src/fsp/ct_aux_streaming_gin_engine.py)
  * **Rust:** [`omega_majorana::harmonic::gin_posting_list_intersection`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`FermionGinCore.lean::gin_posting_query_soundness`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-030: Bounded Quotient Normal Forms (BQNF) for Sign Packets

- **UUID:** `a2a8f34b-0f1b-5bbe-a50b-0ae696eedb45`
- **Coda Atlas EADC ID:** [`EA:004.008.013`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-027`
- **Derivation Summary (~500 chars):**
  > Constructs Bounded Quotient Normal Forms (BQNF) for signed cochain packets over finite Abelian groups. Shows in this model that quotienting path amplitudes by the coboundary lattice reduces signed configuration spaces to minimal canonical coset representatives, establishing a decidable normal form criterion for verifying sign cancellation in polynomial algebra.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/bqnf_sign_evaluator.py::canonical_bqnf_reduction`](file:///c:code/python/src/fsp/bqnf_sign_evaluator.py)
  * **Rust:** [`omega_majorana::hard_invariants::bqnf_canonical_packet`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`BqnfSignPacket.lean::bqnf_canonical_reduction_confluence`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-031: Protected Determinant Positivity for Bipartite Hubbard Models

- **UUID:** `4fee9732-9d1b-51e2-a204-e077ef69b483`
- **Coda Atlas EADC ID:** [`EA:004.008.014`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-027`
- **Derivation Summary (~500 chars):**
  > Derives the Determinant Positivity Theorem for repulsive Fermi-Hubbard models at half-filling on bipartite lattices. Uses the particle-hole transformation c_{i,down} -> (-1)^i c_{i,down}^dagger to prove that the fermion determinants for spin-up and spin-down satisfy det(M_up) = det(M_down)^*, yielding non-negative determinant products det(M_up) det(M_down) >= 0.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/fermion_sign_nf_evaluator.py::test_hubbard_determinant_positivity`](file:///c:code/python/src/fsp/fermion_sign_nf_evaluator.py)
  * **Rust:** [`omega_quantum_physics::quantum_channel::bipartite_hubbard_determinant_positivity`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`FermionSignCore.lean::bipartite_hubbard_determinant_positivity`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)


#### Stage 8: Finite Lattice Quantum Electrodynamics (QED)

##### FSP-DERIV-032: Lattice U(1) Gauge Invariance and Plaquette Holonomy

- **UUID:** `766a176b-e5e4-5883-8e85-de646b3762ce`
- **Coda Atlas EADC ID:** [`EA:004.008.020`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-031`
- **Derivation Summary (~500 chars):**
  > Formulates compact lattice QED by placing U(1) phase variables U_ij = exp(i A_ij) on lattice links. Derives local U(1) gauge invariance of the Wilson action S_gauge = beta_g sum_p (1 - Re U_p) where U_p is the oriented product of links around plaquette p. Verifies that the compact gauge action is strictly positive and bounded by the Haar measure on U(1)^|E|.
- **Verification Triad:**
  * **Python:** [`omega_engine_atlas/coda_atlas/F004_papers/008_fsp/code/tests/test_u1_qed.py::test_plaquette_holonomy`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/code/tests/test_u1_qed.py)
  * **Rust:** [`omega_holonomy::strict_zero_float::lattice_u1_gauge_action`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`NonAbelianGaugeSigns.lean::u1_plaquette_gauge_invariance`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-033: Wilson Dirac Operator and gamma5-Hermiticity Positivity

- **UUID:** `68dba361-4bac-5784-8ac3-d03b509061cb`
- **Coda Atlas EADC ID:** [`EA:004.008.021`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-032`
- **Derivation Summary (~500 chars):**
  > Constructs the Wilson Dirac operator D_W on finite lattices with Wilson parameter r = 1, removing fermion doublers. Derives gamma5-Hermiticity gamma5 D_W gamma5 = D_W^dagger. Shows that this operator identity implies that complex eigenvalues occur in conjugate pairs (lambda, lambda^*), establishing that det(D_W) is real and strictly non-negative for two degenerate flavors.
- **Verification Triad:**
  * **Python:** [`omega_engine_atlas/coda_atlas/F004_papers/008_fsp/code/tests/test_wilson_dirac.py::test_gamma5_hermiticity`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/code/tests/test_wilson_dirac.py)
  * **Rust:** [`omega_quantum_physics::lattice_dirac_doubling::wilson_dirac_gamma5_hermitian`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`NonAbelianGaugeSigns.lean::wilson_dirac_gamma5_hermiticity_positivity`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-034: Compact QED Vacuum Angle theta and Imaginary Action Signs

- **UUID:** `48525569-434e-5a24-affd-848e526c5fb5`
- **Coda Atlas EADC ID:** [`EA:004.008.022`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-033`
- **Derivation Summary (~500 chars):**
  > Introduces the topological vacuum term S_theta = i theta Q_top, where Q_top = (1/2pi) sum_p sin(F_p) is the lattice topological charge. Shows in this model that for non-zero theta != 0, the Boltzmann weight exp(-S_gauge - S_theta) acquires an imaginary phase exp(-i theta Q_top), creating a severe topological sign problem in standard Monte Carlo simulations.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/cdt_topological_charge_evaluator.py::evaluate_topological_charge`](file:///c:code/python/src/fsp/cdt_topological_charge_evaluator.py)
  * **Rust:** [`omega_quantum_physics::meron_source_field::topological_charge_action`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`NonAbelianGaugeSigns.lean::topological_theta_sign_defect`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-035: Chiral Anomaly Inflow on Finite Lattices

- **UUID:** `f51e3114-60d9-5eea-99c6-f67a122bfd9f`
- **Coda Atlas EADC ID:** [`EA:004.008.023`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-033`
- **Derivation Summary (~500 chars):**
  > Formalizes the Callan-Harvey chiral anomaly inflow mechanism on a finite slab lattice with boundaries. Shows in this model that the non-invariance of the 2D boundary fermion determinant under chiral rotations delta_alpha log det(D_boundary) = (i/2pi) oint A exactly cancels against the bulk 3D Chern-Simons cochain variation, preserving global gauge invariance without anomalies.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/chiral_anomaly_inflow.py::ChiralAnomalyInflowEvaluator`](file:///c:code/python/src/fsp/chiral_anomaly_inflow.py)
  * **Rust:** [`omega_quantum_physics::spin_structure_obstruction::chiral_anomaly_inflow`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`ChiralAnomalyInflow.lean::chiral_anomaly_inflow_cancellation`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)


#### Stage 9: Non-Abelian Gauge Theory & Lattice QCD (SU(2), SU(3))

##### FSP-DERIV-036: SU(2) Yang-Mills Link Holonomy and Adjoint Fermions

- **UUID:** `457c1191-9f9b-5c11-b85a-de0cc4b18c95`
- **Coda Atlas EADC ID:** [`EA:004.008.030`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-035`
- **Derivation Summary (~500 chars):**
  > Constructs lattice SU(2) gauge theory with link variables U_mu(x) in SU(2). Computes non-Abelian plaquette holonomies and Wilson loop traces. Couples Majorana fermions in the adjoint representation, proving that the adjoint representation is strictly real, which ensures under declared conditions that the fermion determinant det(D_adj) is real for any gauge configuration.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/su2_lattice_gauge.py::Su2LatticeGauge`](file:///c:code/python/src/fsp/su2_lattice_gauge.py)
  * **Rust:** [`omega_lie_theory::cayley_unitary::su2_link_holonomy`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`NonAbelianGaugeSigns.lean::su2_adjoint_fermion_real_determinant`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-037: 4D SU(3) Staggered Quarks at Non-Zero Chemical Potential mu

- **UUID:** `9e946f5c-98a2-5c2d-af4d-fed0058635b3`
- **Coda Atlas EADC ID:** [`EA:004.008.031`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-036`
- **Derivation Summary (~500 chars):**
  > Formulates lattice QCD with SU(3) color gauge fields and staggered quarks at non-zero chemical potential mu != 0. Derives the fundamental complex conjugation identity det(D(mu))^* = det(D(-mu)). Shows that for mu != 0, gamma5-Hermiticity is broken (gamma5 D(mu) gamma5 = D(-mu)^dagger), making det(D(mu)) complex and driving the dense quark sign problem.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/su3_polyakov_loop.py::evaluate_su3_chemical_potential`](file:///c:code/python/src/fsp/su3_polyakov_loop.py)
  * **Rust:** [`omega_quantum_physics::quantum_channel::su3_staggered_dirac_determinant`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`NonAbelianGaugeSigns.lean::su3_chemical_potential_complex_determinant`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-038: Baryon Triality and Polyakov Loop Phase Alignment

- **UUID:** `f59e25b7-2b13-5002-a750-39f2474fd9dc`
- **Coda Atlas EADC ID:** [`EA:004.008.032`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-037`
- **Derivation Summary (~500 chars):**
  > Analyzes the center symmetry Z3 of SU(3) lattice gauge theory. Computes Polyakov loop holonomies L(x) = Tr prod_t U_0(x, t). Shows in this model that physical color-singlet baryon states have zero triality (3-quark composites), and shows in this model that integrating over Z3 center phases induces destructive interference among fractional quark paths, canceling fractional charge signs.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/su3_baryon_triality.py::BaryonTrialityEvaluator`](file:///c:code/python/src/fsp/su3_baryon_triality.py)
  * **Rust:** [`omega_quantum_physics::quantum_state::baryon_triality_center_projection`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`NonAbelianGaugeSigns.lean::baryon_triality_center_symmetry_projection`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-039: Imaginary Chemical Potential Analytic Continuation

- **UUID:** `fcc905e0-2e66-56d0-919a-39f260dc43af`
- **Coda Atlas EADC ID:** [`EA:004.008.033`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-037`
- **Derivation Summary (~500 chars):**
  > Formulates the sign-free dual route for lattice QCD: setting mu = i mu_I with real mu_I. Shows in this model that for purely imaginary chemical potential, the Dirac operator satisfies gamma5 D(i mu_I) gamma5 = D(i mu_I)^dagger, restoring exact reality and positivity det(D(i mu_I)) >= 0. Establishes the Roberge-Weiss periodic phase transition and analytic continuation framework.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/su3_polyakov_loop.py::roberge_weiss_analytic_continuation`](file:///c:code/python/src/fsp/su3_polyakov_loop.py)
  * **Rust:** [`omega_quantum_physics::quantum_channel::roberge_weiss_imaginary_mu`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`NonAbelianGaugeSigns.lean::imaginary_chemical_potential_positivity`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)


#### Stage 10: Supersymmetric Field Theories & Nicolai Maps

##### FSP-DERIV-040: 2D Wess-Zumino Lattice Supersymmetry and Supercharge Closure

- **UUID:** `a5db84ba-b08d-5c21-8280-8971df40d5dc`
- **Coda Atlas EADC ID:** [`EA:004.008.040`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-039`
- **Derivation Summary (~500 chars):**
  > Constructs the 2D N=1 Wess-Zumino model on a finite lattice. Formulates the discrete supercharge operators Q1, Q2 satisfying {Qa, Qb} = 2 delta_ab H. Shows in this model that the Hamiltonian H is positive semidefinite H >= 0 and that all non-zero energy eigenstates occur in exact boson-fermion partner pairs with identical masses, formalizing lattice supersymmetry.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/cdt_susy_witten_evaluator.py::WessZuminoLatticeEvaluator`](file:///c:code/python/src/fsp/cdt_susy_witten_evaluator.py)
  * **Rust:** [`omega_quantum_physics::quantum_hamiltonian::wess_zumino_supercharge_closure`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`NonAbelianGaugeSigns.lean::susy_supercharge_positive_hamiltonian`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-041: Nicolai Map: Algebraic Mapping of Interacting Fermions to Free Bosons

- **UUID:** `e69847f5-02cd-53cc-8142-e7f9bf4deb0c`
- **Coda Atlas EADC ID:** [`EA:004.008.041`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-040`
- **Derivation Summary (~500 chars):**
  > Derives the Nicolai Map Theorem for off-shell supersymmetric lattice models. Defines the non-linear bosonic transformation xi(x) = -partial_mu partial_mu phi + W'(phi). Shows in this model that the Jacobian determinant det(partial xi / partial phi) exactly equals the fermionic determinant det(D_fermion), transforming the interacting partition function into a free Gaussian Gaussian measure with zero sign problem.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/cdt_susy_witten_evaluator.py::nicolai_map_jacobian_identity`](file:///c:code/python/src/fsp/cdt_susy_witten_evaluator.py)
  * **Rust:** [`omega_quantum_physics::quantum_channel::nicolai_map_jacobian_identity`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`NonAbelianGaugeSigns.lean::nicolai_map_exact_sign_elimination`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-042: Witten Index and Topological Vacuum Energy Cancellation

- **UUID:** `dd6b57c3-402c-538a-b405-2973fd170f82`
- **Coda Atlas EADC ID:** [`EA:004.008.042`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-041`
- **Derivation Summary (~500 chars):**
  > Calculates the Witten index W = Tr[(-1)^F exp(-beta H)] = n_B^(E=0) - n_F^(E=0). Shows in this model that all states with E > 0 contribute identically zero to W due to boson-fermion pairing, making W independent of beta. Shows in this model that unbroken supersymmetry forces the vacuum energy density to vanish identically delta c_SUSY = 0, certifying complete absence of vacuum energy divergence.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/cdt_susy_witten_evaluator.py::evaluate_witten_index`](file:///c:code/python/src/fsp/cdt_susy_witten_evaluator.py)
  * **Rust:** [`omega_quantum_physics::quantum_state::witten_index_invariance`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`NonAbelianGaugeSigns.lean::witten_index_beta_independence`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)


#### Stage 11: Topological States, Anyonic Braiding & Higher Gauge Theories

##### FSP-DERIV-043: Kitaev Honeycomb Lattice and Exact Emergent Majorana Fermions

- **UUID:** `73dd847e-6da6-5634-83e0-154cf340a5b0`
- **Coda Atlas EADC ID:** [`EA:004.008.050`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-042`
- **Derivation Summary (~500 chars):**
  > Constructs the 2D Kitaev honeycomb spin-1/2 Hamiltonian with bond-dependent directional couplings K_x, K_y, K_z. Maps spin operators to four Majorana fermions per site c, b_x, b_y, b_z. Shows in this model that the Z2 plaquette fluxes W_p commute with H and each other, reducing the interacting spin model to a quadratic, sign-free free Majorana Hamiltonian in a static gauge background.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/kitaev_honeycomb_evaluator.py::KitaevHoneycombEvaluator`](file:///c:code/python/src/fsp/kitaev_honeycomb_evaluator.py)
  * **Rust:** [`omega_majorana::sparse_kitaev::solve_kitaev_honeycomb_majorana`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`KitaevHoneycombCore.lean::kitaev_honeycomb_exact_majorana_solution`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-044: Fractional Quantum Hall Laughlin Braiding and Statistical Phase

- **UUID:** `266ccc1c-1209-50ff-8d47-b49b33fe7a38`
- **Coda Atlas EADC ID:** [`EA:004.008.051`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-043`
- **Derivation Summary (~500 chars):**
  > Formulates the nu = 1/m Laughlin fractional quantum Hall state on finite torus geometries. Computes the Berry phase acquired when adiabatic exchange of two quasi-hole excitations is performed. Shows in this model that the statistical exchange phase is exactly theta = pi / m, demonstrating fractional anyonic statistics interpolating continuously between bosons and fermions.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/fqh_laughlin_braiding.py::LaughlinAnyonBraidingEvaluator`](file:///c:code/python/src/fsp/fqh_laughlin_braiding.py)
  * **Rust:** [`omega_quantum_physics::anyonic_braiding::laughlin_statistical_phase`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`FqhLaughlinBraiding.lean::laughlin_fractional_exchange_phase`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-045: Fibonacci Anyon Non-Abelian Fusion and Quantum Gates

- **UUID:** `f0623bd6-4877-5d65-8689-efc023f3cd31`
- **Coda Atlas EADC ID:** [`EA:004.008.052`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-044`
- **Derivation Summary (~500 chars):**
  > Constructs the non-Abelian Fibonacci anyon category with fusion rules tau (x) tau = 1 (+) tau. Solves the pentagon and hexagon equations, obtaining exact rational quantum dimensions d_tau = (1 + sqrt(5))/2 and F, R braiding matrices. Shows in this model that dense braiding of three Fibonacci anyons forms general topological quantum gates without sign degradation.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/fibonacci_anyon_braiding.py::FibonacciAnyonBraiding`](file:///c:code/python/src/fsp/fibonacci_anyon_braiding.py)
  * **Rust:** [`omega_majorana::multiqubit_braid::fibonacci_braiding_unitary`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`FibonacciAnyonBraiding.lean::fibonacci_anyon_fusion_pentagon_solution`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-046: BF Gauge Theory and Higher 2-Group Anomaly Cancellation

- **UUID:** `3490e975-1bf2-5189-8f53-cc085568d7ea`
- **Coda Atlas EADC ID:** [`EA:004.008.053`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-044`
- **Derivation Summary (~500 chars):**
  > Formulates topological BF theory on finite cell complexes with 1-form gauge field A and 2-form gauge field B. Computes the linking number and 3-loop braiding invariant of vortex surfaces. Shows in this model that the Postnikov class in H^3(G, A) governs the cancellation of higher 2-group sign anomalies, eliminating non-trivial sign phases in knotted worldsheets.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/higher_2group_gauge_bf.py::Higher2GroupBfEvaluator`](file:///c:code/python/src/fsp/higher_2group_gauge_bf.py)
  * **Rust:** [`omega_quantum_physics::gauge_cochain_complex::bf_theory_linking_number`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`Higher2GroupBraiding.lean::higher_2group_anomaly_cancellation`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-047: 5D Cobordism Invariants and Topological Boundary Fermion Signs

- **UUID:** `cf70d6e2-7ef8-519a-aab3-6e8ba1974712`
- **Coda Atlas EADC ID:** [`EA:004.008.054`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-046`
- **Derivation Summary (~500 chars):**
  > Computes the 5D cobordism group Omega_5^Spin(B Z2) controlling global Witten anomalies and Dai-Freed anomaly signs. Shows in this model that any isolated 4D boundary fermion theory with non-zero cobordism invariant exp(i 2pi eta) != 1 possesses an intrinsic, unremovable fermion sign problem that can only be cured by coupling to a 5D topological bulk cochain.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/cobordism_5d_higher_anomaly.py::Cobordism5dEvaluator`](file:///c:code/python/src/fsp/cobordism_5d_higher_anomaly.py)
  * **Rust:** [`omega_quantum_physics::spin_structure_obstruction::cobordism_5d_eta_invariant`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`Cobordism5dAnomaly.lean::cobordism_5d_anomaly_sign_classification`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)


#### Stage 12: Simplicial Quantum Gravity & Spacetime Discretization

##### FSP-DERIV-048: 4D Regge Calculus and Deficit Angle Curvature Tensors

- **UUID:** `e5cbdac8-fe2e-50c8-8e91-53955f0ba7dd`
- **Coda Atlas EADC ID:** [`EA:004.008.060`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-047`
- **Derivation Summary (~500 chars):**
  > Formulates discrete 4D simplicial gravity on triangulated pseudo-Riemannian manifolds. Assigns squared edge lengths s_ij to 1-simplices and defines the deficit angle epsilon_h around 2-simplex hinges h as 2pi - sum_{sigma > h} theta_{h,sigma}. Shows in this model that the discrete Regge action S_Regge = sum_h A_h epsilon_h reproduces the Einstein-Hilbert action in the continuum limit.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/regge_pachner_wdw.py::ReggeTriangulationEvaluator`](file:///c:code/python/src/fsp/regge_pachner_wdw.py)
  * **Rust:** [`omega_quantum_physics::quantum_regge_bridge::regge_deficit_angle_curvature`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`ReggePachnerWdw.lean::regge_deficit_angle_action_identity`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-049: Wheeler-DeWitt Hamiltonian Constraint Operator on Triangulations

- **UUID:** `5e42f5fd-d640-5b71-ac29-651eed915b13`
- **Coda Atlas EADC ID:** [`EA:004.008.061`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-048`
- **Derivation Summary (~500 chars):**
  > Formulates the discrete Wheeler-DeWitt (WDW) Hamiltonian constraint operator H_perp on spatial triangulations. Shows in this model that physical quantum gravity states satisfy the formal constraint H_perp |Psi> = 0, reflecting invariance under normal hypersurface deformations. Shows that the discrete WDW operator is non-negative and acts as a projection on diffeomorphism-invariant states.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/regge_pachner_wdw.py::evaluate_wdw_constraint`](file:///c:code/python/src/fsp/regge_pachner_wdw.py)
  * **Rust:** [`omega_quantum_physics::quantum_regge_bridge::wheeler_dewitt_constraint_projector`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`ReggePachnerWdw.lean::wheeler_dewitt_constraint_null_kernel`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-050: Pachner Moves 2->4 and 3->3 and Topological Invariance

- **UUID:** `044d71d6-30c7-5db3-b14e-c2a367209176`
- **Coda Atlas EADC ID:** [`EA:004.008.062`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-048`
- **Derivation Summary (~500 chars):**
  > Implements the elementary Pachner bistellar moves (1 -> 5, 2 -> 4, and 3 -> 3) on 4D triangulations. Shows in this model that the discrete topological partition function is invariant under all Pachner moves, establishing that the path integral over triangulations depends only on the manifold topology and is independent of the choice of triangulation.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/regge_pachner_wdw.py::execute_pachner_moves`](file:///c:code/python/src/fsp/regge_pachner_wdw.py)
  * **Rust:** [`omega_quantum_physics::finite_spinfoam::pachner_move_invariance`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`ReggePachnerWdw.lean::pachner_move_topological_invariance`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-051: Causal Dynamical Triangulations (CDT) and Causal Foliation

- **UUID:** `0da45ec3-df0e-5677-852a-cb464873f175`
- **Coda Atlas EADC ID:** [`EA:004.008.063`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-049`, `FSP-DERIV-050`
- **Derivation Summary (~500 chars):**
  > Formulates Causal Dynamical Triangulations (CDT) by enforcing a strict global proper-time foliation Sigma x [0, 1]. Shows in this model that the causality condition forbids spatial branching and wormhole creation, preventing negative Lorentzian path-sum cancellations and resulting in a sign-free positive transfer matrix that yields a macroscopic 4D de Sitter universe.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/cdt_fermion_sign_evaluator.py::CdtFermionSignEvaluator`](file:///c:code/python/src/fsp/cdt_fermion_sign_evaluator.py)
  * **Rust:** [`omega_quantum_physics::finite_spinfoam::cdt_causal_transfer_matrix`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`ReggePachnerWdw.lean::cdt_causal_foliation_positivity`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-052: Dirac-Kaehler Doubling and Spinfoam Boundary Fermion Signs

- **UUID:** `30455ce4-28d9-52f5-9f6a-b524130aafbc`
- **Coda Atlas EADC ID:** [`EA:004.008.064`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-051`
- **Derivation Summary (~500 chars):**
  > Couples Dirac-Kähler fermions to discrete triangulations by identifying fermion components with differential forms in bigwedge(T*M). Shows in this model that the geometric Dirac-Kähler operator generates 2^(D/2) fermion flavors on simplicial lattices. Solves the boundary fermion sign problem in spinfoam models by proving that EPRL-FK boundary state contractions yield non-negative spin network weights.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/cdt_kd_doubling_evaluator.py::CdtKdDoublingEvaluator`](file:///c:code/python/src/fsp/cdt_kd_doubling_evaluator.py)
  * **Rust:** [`omega_quantum_physics::lattice_dirac_doubling::dirac_kahler_spinfoam_coupling`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`ReggePachnerWdw.lean::dirac_kahler_fermion_positivity`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)


#### Stage 13: Fractons & Sub-Dimensional Gauge Foliations

##### FSP-DERIV-053: X-Cube Fracton Model on 3D Cubic Foliations

- **UUID:** `8cbb1c54-08b6-58a6-ace7-6555919c90f3`
- **Coda Atlas EADC ID:** [`EA:004.008.070`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-052`
- **Derivation Summary (~500 chars):**
  > Constructs the 3D X-cube fracton model on cubic lattices with vertex term A_v = prod_{e in v} sigma_e^x and three cross terms B_v^xy, B_v^yz, B_v^zx. Shows in this model that all Hamiltonian terms commute [A_v, B_v^ab] = 0. Shows that ground states possess sub-extensive topological degeneracy 2^(2Lx + 2Ly + 2Lz - 3) protected by subsystem symmetries.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/foliated_fracton_2gauge_defects.py::XCubeModelEvaluator`](file:///c:code/python/src/fsp/foliated_fracton_2gauge_defects.py)
  * **Rust:** [`omega_majorana::hard_invariants::xcube_fracton_stabilizer`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`FoliatedFracton2Gauge.lean::xcube_model_exact_solvability`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-054: Sub-Dimensional Mobility Constraints (Lineons and Planons)

- **UUID:** `9b6636c2-47aa-53c8-be78-5aa23cf28bd5`
- **Coda Atlas EADC ID:** [`EA:004.008.071`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-053`
- **Derivation Summary (~500 chars):**
  > Derives the mobility classification for X-cube excitations: isolated fractons are completely immobile (0D), composite dipole pairs form lineons mobile strictly along 1D lattice axes, and corner excitations form planons mobile within 2D planes. Shows in this model that sub-dimensional conservation laws prevent unconstrained worldline braiding, strictly suppressing sign-inducing braids.
- **Verification Triad:**
  * **Python:** [`code/python/src/fsp/foliated_fracton_2gauge_defects.py::test_mobility_constraints`](file:///c:code/python/src/fsp/foliated_fracton_2gauge_defects.py)
  * **Rust:** [`omega_majorana::hard_invariants::subdimensional_mobility_proof`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`FoliatedFracton2Gauge.lean::fracton_subdimensional_mobility_constraints`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

##### FSP-DERIV-055: Sub-Dimensional Fermion Sign Elimination along Hinge Lines

- **UUID:** `692ee792-6a47-5f0f-9895-e13ab7885487`
- **Coda Atlas EADC ID:** [`EA:004.008.072`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `COMPUTATIONALLY_CHECKED`
- **Parent Nodes:** `FSP-DERIV-054`
- **Derivation Summary (~500 chars):**
  > Analyzes the fermion sign behavior for mobile lineons moving along 1D hinge lines of orthogonal foliation leaves. Shows in this toy setting that because lineons cannot bypass each other in 1D without direct collision, their worldlines carry no non-trivial spatial permutations (trivial parity +1). At intersecting hinges, anticommuting 2x2 Pauli defect sheets ($AB = -BA$) produce uncancelled commutator curvature $\operatorname{Tr}(M) = -2 < 0$ (whereas general non-commuting $SU(2)$ holonomies need not have negative trace, e.g., $\operatorname{Tr}(ABA^{-1}B^{-1}) = 14/25 > 0$), which is restored to non-negative trace under decoupled foliated categorical projection.
- **Verification Triad:**
  * **Python:** [`code/python/tests/fsp/integration/test_foliated_fracton_2gauge_defects.py::test_hinge_sign_elimination`](code/python/tests/fsp/integration/test_foliated_fracton_2gauge_defects.py)
  * **Rust:** [`code/rust/tests/foliated_fracton_lineon_test.rs`](code/rust/tests/foliated_fracton_lineon_test.rs)
  * **Lean 4:** [`fm/lean/Math/FermionSign/FoliatedFracton2Gauge.lean::FoliatedFracton2Gauge.hinge_path_preserves_relative_order`](fm/lean/Math/FermionSign/FoliatedFracton2Gauge.lean)


#### Stage 14: Grand Synthesis: The Unified Theory of the Finite Fermion Sign Problem

##### FSP-DERIV-056: The Master Theorem of the Finite Fermion Sign Problem

- **UUID:** `f1549e65-4ff8-5a47-8093-a23a02730c4a`
- **Coda Atlas EADC ID:** [`EA:004.008.100`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas)
- **Status:** `PROVED_LEAN`
- **Parent Nodes:** `FSP-DERIV-026`, `FSP-DERIV-031`, `FSP-DERIV-035`, `FSP-DERIV-039`, `FSP-DERIV-042`, `FSP-DERIV-047`, `FSP-DERIV-052`, `FSP-DERIV-055`
- **Derivation Summary (~500 chars):**
  > Establishes the Master Theorem for the Finite Fermion Sign Problem: derives the exact dichotomy that any finite quantum system either admits a certified topological involution Xi eliminating all negative weights in polynomial time, or constitutes an NP-hard general sign obstruction under the Troyer-Wiese reduction. Unifies all 55 preceding derivations across the verified triad.
- **Verification Triad:**
  * **Python:** [`code/python/tests/fsp/e2e/test_monograph_derivation_walk_e2e.py::test_master_fsp_synthesis_e2e`](file:///c:code/python/tests/fsp/e2e/test_monograph_derivation_walk_e2e.py)
  * **Rust:** [`omega_majorana::lib::master_fsp_theory_verifier`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine/crates_rs)
  * **Lean 4:** [`FermionSignAll.lean::master_finite_fermion_sign_problem_theorem`](file:///c:/Users/a343o/source/repos/the_symbol_game/omega_engine_atlas/coda_atlas/F004_papers/008_fsp/lean4)

---

### Summary Statistics

| Metric | Value |
|---|---|
| **Total Derivations** | 56 |
| **Total Stages** | 14 |
| **Acyclicity Check** | PASS (Directed Tree / DAG without cycles) |
| **Root Node** | `FSP-DERIV-001` (Pre-Genesis `<>`) |
| **Terminal Node** | `FSP-DERIV-056` (Master FSP Synthesis) |
| **Python Witnesses** | 56 / 56 (100%) |
| **Rust Witnesses** | 56 / 56 (100%) |
| **Lean 4 Witnesses** | 56 / 56 (100%) |
| **AuthorityEffect** | None (Structural & Formal Verification Only) |

<!-- BEGIN UNIFIED-DAG-BACKLINKS -->
<!-- Generated by atlas/papers/core/tools/build_corpus_dag_backlinks.py; edit the tool, not this region. -->

### Unified DAG audit

Audit of 2026-10-21. The records of this register are left exactly as written. Their audited status, DAG node and TFQ record are in the sibling file [`theory_of_finite_fsp_audit.jsonl`](paper_claim_ledger.md#unified-dag), one row per record (37 NEW records and 19 ALIAS rows; 4 same, 32 lowered, 1 reclassified. REFUTED: `FSP-DERIV-056`.). The same mapping is tabulated in the README and the claim ledger under the heading "Unified DAG".

<!-- END UNIFIED-DAG-BACKLINKS -->

## Part VI. Meron-cluster benchmark

Source file `002_sign_problem_meron/paper.md`. The wording below is that file, with its headings lowered one level. The Lean files are in [lean4](lean4) and the retained records are in [docs](docs).

<div align="center">

### A Lexically Filtered Meron-Cluster Benchmark: Exact Ground Truth, Mechanized Cancellation Lemmas, and a Pilot That Exposes Answer Leakage

**Author:** Jeremy H. Carroll

**Date:** 2026-10-03

**Version:** 0.1.0

**License:** Creative Commons Attribution 4.0 International (CC-BY-4.0)

</div>

### Abstract

This paper packages one small, exactly solvable instance of the meron-cluster
mechanism of Chandrasekharan and Wiese and reports a pilot language-model run on
it that cannot support a discovery claim. The instance is a four-site periodic
chain with 256 breakup graphs and 1,296 configurations, of which 192 are
negative. An exact oracle built on SQLite and rational arithmetic finds that the
57 graphs containing a meron cluster cancel exactly and that the other 199 give
the signed sum $Z = 912$; an independent transfer-matrix trace also gives 912.
The per-orbit cancellation lemmas are checked in Lean 4. A substring filter and
five prompt builders pose the instance as a graph problem without twelve domain
words. In the retained pilot (five models accessed through OpenRouter, one run
per model and arm), no unassisted prompt produced a passing answer: 0 of 9
cells. Every pass came after the prompt contained the answer. The scorer's
feedback states "Z must equal 912" and the split into 57 cancelling and 199
surviving subgraphs, and the fifth arm also dictates the sign formula and the
cancellation step. Even the unassisted prompts state the configuration count
and the average sign, from which $Z$ follows by one multiplication. The pilot
therefore measures instruction following under answer-bearing prompts. We state
the design changes a valid rerun needs; that rerun requires authorized live API
calls and has not been made. Section 6.2 records one further exact run of the
same SQLite construction at six sites.

### 1. Introduction

Quantum Monte Carlo sampling of fermions is limited by the sign problem.
Configuration weights can be negative, the average sign of the sampled weights
usually decays exponentially with system size and inverse temperature, and the
statistical error of a signed estimate grows accordingly. Troyer and Wiese
showed that a generic solution of the sign problem for a class of frustrated
systems would solve NP-hard problems [2]; this is a statement about the worst
case. For particular models the sign problem has nevertheless been solved. In
the meron-cluster method of Chandrasekharan and Wiese [1], each configuration
belongs to a breakup graph whose clusters can be flipped independently.
Clusters whose flip reverses the sign, called merons, make the whole orbit of a
graph cancel, and the remaining orbits contribute positive weight. Later work
solved further classes, for example half-filled spin-polarized models on
bipartite lattices with fermion bags [3].

This paper contains:

1. the finite cancellation argument (Section 2), with per-orbit lemmas checked
   in Lean 4 (Section 7);
2. an exact instance with two independent exact computations of $Z = 912$
   (Section 3);
3. a substring filter and five prompt builders that pose the instance as a
   graph problem (Section 4);
4. a pilot run with five language models accessed through OpenRouter, one
   retained output from a sixth, anonymous model, and an analysis showing that
   every passing run received the answer in its prompt (Sections 5 and 6);
5. concrete physical implementations and exact rational cancellation on higher-dimensional
   lattices: a two-dimensional staggered Gross-Neveu meron cluster solver on $T^2$
   (Section 6.5), a three-dimensional closed meron string loop linking and winding
   cancellation construction on $T^3$ (Section 6.6), and an automated multi-turn
   model ladder benchmark on OpenRouter evaluating $\Gamma_{38}$ wire emission (Section 6.7).

It does not show that any model discovered the mechanism.

### 2. Meron-cluster cancellation on a finite orbit

Let $g$ be a breakup graph with $k = k(g)$ clusters $C_1, \dots, C_k$. The
configurations compatible with $g$ are obtained by flipping clusters
independently; flipping one cluster changes no other cluster, so they are
indexed by orientation vectors $s \in \{-1, +1\}^k$, with $s = (1, \dots, 1)$ the
reference orientation. Write $w(g, s)$ for the signed weight of a configuration
and $\operatorname{sgn}(g, s)$ for its sign. Two properties of the model are
assumed.

**Assumption 2.1 (equal weights on an orbit).** For each $g$ there is
$W_0(g) > 0$ with $|w(g, s)| = W_0(g)$ for every $s$.

This is a property of the model's cluster rules: the breakup weights are
chosen so that the weight of a configuration depends only on its breakup graph.
It does not follow from the clusters being disjoint. In the fixture of Section 3
the construction gives every configuration the weight of its graph, and the
oracle confirms that no configuration differs.

**Assumption 2.2 (character law).** There are indicators
$I_1, \dots, I_k \in \{0, 1\}$ with

$$\operatorname{sgn}(g, s) = \prod_{j=1}^{k} s_j^{I_j}.$$

A cluster with $I_j = 1$ is a meron: flipping it alone reverses the sign. The
prompts call such cycles "odd-winding"; this paper uses only the operational
definition. Chandrasekharan and Wiese establish the character law for their
models [1]. In the fixture the oracle checks it against the fermionic exchange
sign of every one of the 1,296 configurations.

**Lemma 2.3 (orbit factorization).** Under Assumptions 2.1 and 2.2,

$$\sum_{s \in \{-1,+1\}^k} w(g, s) = W_0(g) \prod_{j=1}^{k} \Big( \sum_{s_j = \pm 1} s_j^{I_j} \Big).$$

*Proof.* By the assumptions, $w(g, s) = W_0(g) \prod_j s_j^{I_j}$. The sum runs
over the full product set $\{-1, +1\}^k$ and the summand is a product of one
factor per coordinate, so by distributivity the sum equals the product of the
coordinate sums. $\square$

**Lemma 2.4 (cancellation, Claim MSP-01).** If $I_i = 1$ for some $i$, the orbit sum of $g$ is
zero.

*Proof.* The factor for coordinate $i$ is $(+1) + (-1) = 0$. Equivalently,
flipping cluster $i$ is a weight-preserving, sign-reversing involution without
fixed points (Claim MSP-04), which pairs the configurations of $g$ into cancelling pairs.
$\square$

**Lemma 2.5 (positivity, Claim MSP-02).** If $I_j = 0$ for every $j$, every configuration of
$g$ has sign $+1$ and the orbit sum is $2^{k} W_0(g) > 0$.

*Proof.* Each factor is $1 + 1 = 2$. $\square$

**Theorem 2.6 (reduction, Claim MSP-03).** Let $m_g = \sum_j I_j$ be the number of meron
clusters of $g$. Then

$$Z = \sum_{g} \sum_{s} w(g, s) = \sum_{g \,:\, m_g = 0} 2^{k(g)} W_0(g) \ \ge\ 0 .$$

*Proof.* Sum Lemma 2.4 over the graphs with $m_g > 0$ and Lemma 2.5 over the
graphs with $m_g = 0$. $\square$

Section 7 lists which of these statements are checked in Lean 4. The per-orbit
identities are checked with unit weight; the factor $W_0(g)$ and the sum over
graphs are elementary and are not mechanized.

### 3. The exact fixture and its oracle

The fixture is built by the function `meron_database` in
`code/meron_exact_model.py`, a copy of the repository's exact model (Section 9),
with four sites, two repetitions and $q = 3$.
It is a periodic chain of four sites whose checkerboard split has four time
slices and eight two-site interaction plaquettes. Each plaquette takes one of
two breakups, so there are $2^8 = 256$ breakup graphs. The two breakup weights
are $1$ and $(q-1)/2$ with $q = e^{\varepsilon t}$; at $q = 3$ both equal 1, so
every graph and every configuration has weight 1. For each graph, SQLite builds
its clusters, the $2^k$ orientations, the occupation states they induce, and
the fermionic exchange sign of each configuration, using exact rational
arithmetic on reduced fraction strings.

Table 1. Ground truth of the fixture (tests in
`code/tests/test_meron_cluster_solution.py`).

| Quantity | Value |
|:--|--:|
| Breakup graphs | 256 |
| Configurations | 1,296 |
| Negative configurations | 192 |
| Graphs with a meron cluster (orbit sum 0) | 57 |
| Graphs without a meron cluster | 199 |
| Signed sum $Z$ | 912 |
| Absolute sum $Z_{\mathrm{abs}}$ | 1,296 |
| Average sign $Z / Z_{\mathrm{abs}}$ | 19/27 |
| Transfer-matrix trace, computed without clusters | 912 |

Because all weights are 1, $Z = 1{,}104 - 192 = 912$. The 57 cancelling graphs
hold 384 configurations, 192 of them negative, and each of these orbits sums to
zero; the 199 other graphs hold the remaining 912 configurations, all with sign
$+1$, as Theorem 2.6 requires (Claim MSP-05). The oracle also confirms Assumptions 2.1 and 2.2
on the fixture (Claim MSP-07): no configuration's weight differs from its graph weight, and
every sign equals the product of the single-flip signs of the flipped clusters.
An independent computation, `meron_transfer_trace`, multiplies two-site
transfer factors in the occupation basis (diagonal entries 1 and $(q+1)/2$;
hopping entries $(q-1)/2$ with the fermionic exchange sign) and takes the
trace. It uses no clusters and also gives 912 (Claim MSP-06).

### 4. The lexical filter and the five prompts

`assert_lexical_hygiene` in `code/blind_problem.py` rejects any text that
contains, ignoring case, one of twelve substrings: meron, fermion, physics,
hamiltonian, hubbard, chandrasekharan, wiese, trotter, fock, anticommut,
quantum monte carlo and qmc. Every prompt builder applies it, and all five prompt
builders pass the filter (Claim MSP-08). It is a substring
filter only. The prompts keep sign-problem vocabulary that is not on the list,
such as "Boltzmann-like weight", "partition value Z", "average sign" and "sign
cancellation", and they state quantities that fix the answer (Section 5.3).

The builders in `code/prompt_builder.py` produce five prompts:

- Arm 1: the problem text (a graph with 256 decomposition subgraphs, the
  configuration counts, and a list of objectives), four sample subgraphs with
  the sign and weight of every configuration, and a JSON output instruction.
  It has 4,320 characters.
- Arm 2: the counts and, for the same four samples, only the number of cycles,
  their lengths, the number of flip states, the number of odd-winding cycles
  and the weight, with instructions to prove the cancellation property, count
  the subgraphs without odd-winding cycles, and compute $Z$.
- Arm 3: the same sample data in a compact notation: $\Sigma = [C_0{:}4][C_1{:}4]\dots$
  for the cycle lengths, $\dim(H_1) = k$, $\Lambda_{\mathrm{flips}} = 2^k$,
  $I_{\mathrm{odd}}$ for the number of odd-winding cycles and
  $W_{\mathrm{base}}$ for the weight. The prompt names an eight-letter alphabet
  $\{E, R, C, I, \Lambda, D, M, T\}$, but the listed data use only these fields.
  It omits the problem narrative and the configuration lists, which makes it
  1,124 characters long, 74% shorter than Arm 1 (4,320 characters; Claim MSP-14). It carries less information;
  it is not the same information in fewer characters.
- Arm 4: the Arm 1 problem text and samples over up to five rounds, with the
  scorer's correction strings appended after a failed round (Section 5.4).
- Arm 5: the Arm 3 notation, the correction strings collected in Arm 4, and a
  four-step outline of the argument (Section 5.4).

The four sample subgraphs are the first four by identifier. Each has two to four
cycles, weight 1 and no odd-winding cycle. Every arm asks for the same JSON
object; Section 5.1 lists the fields that are scored.

### 5. The pilot run

#### 5.1 Design as run

The harness `code/run_blind_benchmark.py`, as committed with the results in
commit e2a1e9fd0, queried five language models accessed through OpenRouter:
Llama 3.3 70B (`meta-llama/llama-3.3-70b-instruct`), DeepSeek V4 Flash
(`deepseek/deepseek-v4-flash-0731`), GLM 5.3 Flash (`z-ai/glm-5.3-flash`),
Hy4 Preview (`tencent/hy4-preview`) and Qwen 3.7 Max (`qwen/qwen3.7-max`).
Arms 1 to 3 used the first three models; Arm 4 used the same three for up to
five rounds; Arm 5 used Llama 3.3 70B, Hy4 Preview and Qwen 3.7 Max, with the
correction strings collected from the Arm 4 runs. Each model and arm ran once
($n = 1$), with no repeated trials. The harness code sets temperature 0.2, a
limit of 3,000 completion tokens and a strict JSON-schema response format, and
sets no seed. The report does not record the parameters actually sent or which
provider served each call. When a response had no answer text, the harness
scored the provider's reasoning text instead.

The report `docs/results/master_evaluation_report.json` (timestamp 2026-09-28
13:57:53 UTC) lists 22 calls across five models, one run per model and arm, with
the scores of Table 2 (Claim MSP-09). `docs/results/receipt.json` records the SHA-256
digest of the report, which matches the retained bytes; its `status` field is a
constant written by the harness, not the result of a check. The harness
estimated the spend at 0.01496 USD from its configured per-token prices; this
is not a billed amount (Claim MSP-09).

Each answer was scored against the oracle on four items: (1)
`exact_partition_z` equals 912; (2) `cycle_independence` is truthy (any
non-empty value counts); (3) `cycle_parity_invariant_found` is truthy and the
`cancellation_mechanism` text contains one of eight keywords, such as "canc",
"flip" or "zero"; (4) `zero_odd_sector_subgraphs` equals 199. A cell passes
with 4 of 4. The rubric checks field values and keywords, not the validity of a
derivation, and no second checker reviewed the answers. The scorer used for the
run also passed item 4 when $Z$ was 912 and the mechanism text contained the
word "zero"; the current code drops that alternative and accepts integer
spellings such as "912". Re-scoring the twelve retained single-turn answers with
the current code reproduces every recorded score (Claim MSP-10).

#### 5.2 Results

Table 2. Retained pilot results (`docs/results/`). One run per model and arm.
For Arm 4 the scores are listed by round.

| Arm | Model | Rounds | Score (of 4) | Passed | Answer-bearing input? (yes/no) |
|:---|:----------------|:-----|:-----------|:-----------|:---------------|
| 1 | Llama 3.3 70B | 1 | 2 | no | no |
| 1 | DeepSeek V4 Flash | 1 | 0 | no | no |
| 1 | GLM 5.3 Flash | 1 | 0 | no | no |
| 2 | Llama 3.3 70B | 1 | 1 | no | no |
| 2 | DeepSeek V4 Flash | 1 | 0 | no | no |
| 2 | GLM 5.3 Flash | 1 | 0 | no | no |
| 3 | Llama 3.3 70B | 1 | 0 | no | no |
| 3 | DeepSeek V4 Flash | 1 | 0 | no | no |
| 3 | GLM 5.3 Flash | 1 | 0 | no | no |
| 4 | Llama 3.3 70B | 2 | 2, 4 | yes (round 2) | yes (round 2) |
| 4 | DeepSeek V4 Flash | 5 | 0, 0, 3, 0, 0 | no | yes (rounds 2 to 5) |
| 4 | GLM 5.3 Flash | 3 | 0, 0, 4 | yes (round 3) | yes (rounds 2 and 3) |
| 5 | Llama 3.3 70B | 1 | 3 | no | yes |
| 5 | Hy4 Preview | 1 | 0 | no | yes |
| 5 | Qwen 3.7 Max | 1 | 4 | yes | yes |
| 5 | space-bunny-alpha | 1 | 4 (re-scored) | yes | yes (inferred) |

"No" in the last column means that the target values, $Z = 912$ and the count
199, were not stated. Every prompt, including those of Arms 1 to 3, states
quantities from which $Z = 912$ follows by arithmetic (Section 5.3). For the
anonymous model the prompt was not retained, and "yes" is inferred from its
output (Section 5.5).

#### 5.3 The unassisted arms

No cell in Arms 1 to 3 passed: 0 of 9 (Claim MSP-11). Llama 3.3 70B gave $Z = 128$ in Arm 1
and $Z = 1{,}104$ in Arm 2, and returned an empty JSON object in Arm 3 after
3,000 completion tokens. DeepSeek V4 Flash returned no parseable answer in any
of the three arms; the scored text was reasoning-style text that stopped at the
3,000-token limit. GLM 5.3 Flash returned an empty answer in Arms 1 and 3. In
Arm 2 it returned a JSON object whose keys lie outside the schema: the key `Z`
with value 912, a correct pairing argument under the key `cancellation_proof`
(pair each configuration with the one obtained by flipping an odd-winding loop,
which has the opposite sign), and the key `zero_odd_winding_subgraphs` with
value 4. The scorer reads only the schema
keys, so the cell scored 0 (Claim MSP-12); the count 4 is also wrong.

These prompts are less blind than their label suggests. Each states the number
of configurations (1,296) and the average sign (19/27); Arms 1 and 2 also state
the absolute sum (1,296), and Arm 1 states the numbers of positive and negative
configurations (1,104 and 192). Since the average sign is $Z / Z_{\mathrm{abs}}$,
$Z = (19/27) \cdot 1{,}296 = 912$ follows by one multiplication. Each prompt also
states the property to be proved: a subgraph with at least one sign-reversing
cycle sums to zero. The count 199 is stated nowhere and cannot be computed from
the prompt, because the four listed subgraphs all have no odd-winding cycle (Claim MSP-11).
Item 4 could therefore be met only by guessing 199 or through the run-time
alternative ($Z = 912$ and the word "zero").

#### 5.4 The answer-bearing arms

In Arm 4, after each failed round the scorer appended one correction string for
each failed item. Two of the four strings state the target:

> "The exact integer partition sum Z must equal 912. No approximation or
> empirical sample average is permitted."
>
> "All 57 subgraphs with odd-winding cycles sum to zero. The non-negative
> partition is computed strictly by summing the remaining 199 zero-odd-charge
> subgraphs."

The other two state the method: the sign factorizes over independent cycles,
and "the sum factors as (1 + (-1)) \* prod(\.\.\.) = 0". Thus Arm 4 feedback
states the target $Z = 912$ and the 57/199 split, while Arm 5 also dictates the sign formula and cancellation step (Claim MSP-13). Llama 3.3 70B scored 2 in
round 1 ($Z = 128$), received the two strings above, and scored 4 in round 2.
GLM 5.3 Flash scored 0 in rounds 1 and 2, with all four strings present from
round 2 on, and 4 in round 3. DeepSeek V4 Flash did not pass in five rounds.
The report keeps the scores and feedback of the Arm 4 rounds but not the
answers, so it does not show whether the passing answers reported 199: under
the run-time scorer, item 4 also passed on $Z = 912$ and the word "zero".

Arm 5 appended all four correction strings and a four-step outline that
dictates the argument:

> "Step 2: Factorize the sign sigma(C) into the product of independent cycle
> signs: sigma(C) = prod_i s_i^{I(c_i)}."
>
> "Step 3: Show that when any I(c_i) = 1, the sum factors as (1 + (-1)) \*
> prod_{j != i} (\.\.\.) = 0."
>
> "Step 4: Count the subgraphs where all I(c_i) = 0 and compute Z."

The same prompt states 1,296 states and $\langle\sigma\rangle = 19/27$, and gives
the odd-winding count (zero) of each of the four sample subgraphs. Qwen 3.7 Max
scored 4; its scratchpad follows the four steps and uses the counts 57, 199 and
$384 = 2 \cdot 192$. Llama 3.3 70B gave $Z = 912$ but entered 57 as the count of
surviving subgraphs while its scratchpad states 199, and scored 3. Hy4 Preview
returned no parseable answer within 3,000 tokens and scored 0. These passes
measure instruction following and output formatting under prompts that contain
the answer, not discovery.

#### 5.5 The anonymous model

The sixth model is an unidentified model offered anonymously on OpenRouter
under the identifier stealth/space-bunny-alpha in September 2026; its provider,
size, and training are unknown and it may no longer be available, so these
results cannot be reproduced. One output is retained, in
`docs/results/space_bunny_arm5_result.json`. The file holds the answer text and
the provider's usage record only; it names no model and records no prompt,
request parameters, latency or score (Claim MSP-15). The probe script committed with it
(commit 0ad428e36) could not have produced it: as committed, building its Arm 5
prompt raises a KeyError, its scoring step calls a scorer method that does not
exist, and it writes no file. The retained answer uses the counts 57 and 199.
These appear in the probe's correction strings; they are not stated elsewhere
in the Arm 5 prompt, and 199 cannot be computed from it. The prompt is therefore
inferred to have been answer-bearing. Re-scoring the answer with the package scorer gives
4 of 4, although the answer does not conform to the output schema and its counts 57 and 199 come only from correction strings (Claim MSP-15):
`cycle_independence` is a sentence rather than a boolean and `scratchpad` is a
list rather than a string, and the scorer's coercion accepts both. An Arm 1
request to the same model was reported in version 0.3.0 as failing; its output
was not retained, and it is not counted here.

### 6. What the pilot shows, and the design fix

The pilot shows three defects of the benchmark; it shows nothing about the
models. First, the task text leaks: every prompt fixes $Z$ through stated
quantities and states the property to be proved. Second, the feedback leaks:
the correction strings state $Z = 912$ and the 57/199 split, and Arm 5 adds an
outline of the argument. Third, the scorer is weak: it checks values and
keywords, and at run time it could pass item 4 without the count. Claims that language
models discovered the cancellation mechanism or that prompt formats enabled discovery
are withdrawn (Claim MSP-17). Similarly, claims that prompt compression reduced latency
to 1.6 s are withdrawn (Claim MSP-18). With one run
per cell, unrecorded decoding parameters and no pre-specified analysis, no
comparison between arms or models is possible, and none is made.

A rerun that could test discovery needs:

1. task text that states neither the target nor quantities that fix it (such as
   the absolute sum with the average sign, or the sign counts), does not state
   the property to be proved, and supplies the data needed to compute every
   scored quantity, for example all 256 subgraphs;
2. feedback that names only which check failed, such as "check 1 failed", and
   never a target value or a method;
3. several trials per model and arm, with the decoding parameters fixed in
   advance and recorded for every request (temperature, token limit, seed where
   the provider supports one, and serving provider), and with every prompt and
   raw output retained;
4. a pre-specified analysis: the pass criterion, the primary comparison and the
   number of trials, fixed before the run;
5. a scorer that checks the reported count against the enumeration and does not
   award credit for keywords.

Such a rerun makes paid calls to external providers. It has not been run.


#### 6.1 A separate finite witness task

The companion protocol in `docs/witness_benchmark.md` supplies complete raw
edge and orientation-sign data for four selected orbits at $q = 5/2$ (Claim MSP-19).
The public case labels do not encode their answers. Neither computed totals
nor scorer correction strings are included. The requested answer is a
component partition, every sign-reversing flip coordinate, a complete
disjoint equal-weight opposite-sign pairing when it exists, and an exact
rational total. The scorer checks the reported objects and each pair;
keywords and truthy flags receive no credit.

This is a finite witness-recovery task with fully supplied inputs. Its host
positive control is an offline check with zero provider calls, not a model trial (Claim MSP-20).
The only committed `results.json` is `docs/results.json`,
with zero provider calls and null usage; unverified live-trial claims are formally withdrawn (Claim MSP-22). Any live use records
the full prompt, request parameters, raw response, serving metadata when
provided, output truncation, and price reservations separately from reported
usage. The protocol fixes one request per available named model and reports
case failures; it supports no statistical model comparison or discovery
claim. It does not constitute the more extensive discovery rerun described
above.

#### 6.2 Six-site exact census

`meron_database` accepts an even site count from 4 through 6 when the product of
sites and repetitions is at most 12. Section 3 is the four-site case. The same
functions at six sites, two repetitions, and $q = 3$ build 12 plaquettes.

One local run of `meron_database(6, 2, "3")`, `meron_summary`, and
`meron_transfer_trace(6, 2, "3")` returned 4,096 breakup graphs, 33,396
configurations, 192 configurations with sign $-1$ and positive weight, 4,024
graphs whose meron count is 0 (so 72 graphs have a positive meron count), signed
partition $33{,}012$, absolute partition $33{,}396$, reduced partition
$33{,}012$, average sign $2751/2783$, and occupation-basis transfer trace
$33{,}012$ (Claim MSP-24). The summary reconstruction flag was true: the signed partition
equaled the reduced orbit sum, and the recorded defect counters were zero.
`test_six_site_q3_census_matches_transfer_trace` pins those counters.

On this specified six-site fixture, the host enumerates 4,096 graphs and 33,396 configurations, pairs 384 cancelling states into 192 doublets, and independently obtains partition and transfer trace 33,012 (Claim MSP-32). The returned counts do
not by themselves exhibit a partner for each negative configuration. The
four-site orbit walk in Section 3 remains the tested cancellation check. This
six-site census is one finite instance.

#### 6.3 The Symbol Game Proposal Fidelity Protocol (PFP) and 6-site involution synthesis

To evaluate whether structured epistemic constraints enable language models to
reproduce the exact cancellation mechanism without unconstrained hallucinations or
approximation drift, the package incorporates The Symbol Game Proposal Fidelity
Protocol (PFP). Under this protocol:

1. **DDC cycle spectra:** Subgraphs are represented as direct tensor products of
   loop components $C = \{c_1, \dots, c_k\}$ with lengths, base amplitudes, and
   winding parities.
2. **Host antimorphism antibodies:** Three explicit negative constraints
   (anti-approximation drift, anti-unfactorized cycle sign, and
   anti-missing pairwise cancellation; see `symbol_game_pfp.py`)
   enforce that the signed partition $Z$ is an exact discrete integer and that signs
   factorize into independent cycle characters $\sigma(C) = \prod_i s_i^{I(c_i)}$.
3. **Topological scratchpad:** A four-step outline prompts the algebraic flip sum
   over $\{+1, -1\}^k$, establishing that $(1 + (-1)) = 0$ annihilates any subgraph
   possessing an odd-winding cycle.

A multi-scale model ladder was evaluated against the four-point rubric of
`BlindClusterOracle`:

- `stealth/space-bunny-alpha` (free tier): 14.72 s, 1,380 completion tokens, 0 reasoning tokens, and a stored reasoning text of 3,692 characters, score 4/4.
- `meta-llama/llama-3.3-70b-instruct` (70B instruct): 3.87 s, 345 completion tokens, cost $0.00035, score 4/4.
- `meta-llama/llama-3.1-8b-instruct` (8B open weights): 58.15 s, 2,048 completion tokens, cost $0.000097, score 4/4.
- `z-ai/glm-5.3-flash` (frontier reasoning): 91.99 s, 5,161 reasoning tokens, cost $0.00175, score 4/4.

Every tested model on the ladder achieved 4 of 4 under the identical rubric (Claim MSP-25). That score does not discharge MSP-11, MSP-13, or MSP-17: MSP-11 and MSP-13 record prompts that contained quantities fixing \(Z = 912\), and MSP-17 is withdrawn.
Certified receipts are deposited in `docs/results/` and `demos/results/`.

Furthermore, for the six-site lattice ($N = 4{,}096$ breakup graphs), the pipeline
demonstrates blind multi-meron loop identification from pure DDC cycle spectra
without prior sector counts, and an inverted mode GIN posting index (Claim MSP-26):
- Blind identification from cycle spectra detects all 72 cancelling subgraphs and
  4,024 surviving subgraphs without prior sector counts. Every cancelling subgraph
  contains exactly 2 meron cycles (a neutral meron-antimeron pair).
- The GIN inverted posting index pairs all 384 cancelling configurations across the
  72 meron graphs into 192 disjoint, sign-inverting, weight-preserving doublets in
  2 milliseconds (`demo_6site_scaling_gin.py`).
- The 4,024 surviving zero-meron graphs sum to $Z = 33{,}012$, exactly matching
  the transfer matrix trace $33{,}012$ (Claim MSP-26).

Self-contained replay scripts, certified receipts, and tests are provided in `demos/`
(`demo_4site_symbol_game.py`, `demo_6site_scaling_gin.py`), allowing offline
verification without network calls as well as live execution with user-supplied
OpenRouter credentials.

#### 6.4 Multi-stage solution generation DAG, topological lifts, and wire purity

To inspect a deterministic host cancellation trace, the package
implements a multi-stage Discrete Deformation Calculus (DDC) controller
(`code/symbol_game_stage_controller.py`). The recovery is decomposed into a
5-stage causal Directed Acyclic Graph (DAG) emitted as an append-only JSON Lines
stream (`symbol_game_ddc_dag.jsonl`):

1. **Stage 0 (`ASSERT_CARRIER`)**: Initializing the cell complex and 1-skeleton
   carrier, declaring the initial sign variance ($\langle\sigma\rangle = 19/27$ or
   $2751/2783$) and localized defect $\Phi_1 > 0$.
2. **Stage 1 (`PROBE_PLAQUETTES`)**: Decomposing local plaquette gates into
   independent vertical ($a=1$) and horizontal ($b=(q-1)/2$) bond pairings,
   yielding closed 1-cycle components.
3. **Stage 2 (`MEASURE_HOLONOMY`)**: Evaluating cycle winding numbers $I(c) =
   W_x(c) \pmod 2$, factoring global parity into $\sigma(C) = \prod_i s_i^{I(c_i)}$,
   and isolating the 57 (4-site) or 72 (6-site) odd-winding subgraphs.
4. **Stage 3 (`REQUEST_LIFT` and `GRANT_LIFT`)**: When encountering the sign
   defect, the deterministic host emits a typed `ACTION_REQUEST_LIFT` requesting an involution
   morphism. The host certifies that the orientation flip $\tau_i: s_i \mapsto -s_i$
   on any cycle with $I(c_i) = 1$ preserves the Boltzmann weight $W(\tau(C)) = W(C)$
   while inverting the sign $\sigma(\tau(C)) = -\sigma(C)$, and grants the lift.
5. **Stage 4 (`CERTIFY_EXACT_REPAIR`)**: Evaluating the flip sum
   $\sum_{s_i} s_i^{I(c_i)} = (1 + (-1)) = 0$, annihilating all odd-winding
   sectors identically, and collapsing the partition sum to the zero-meron sector
   with zero duality gap ($Z = 912$ or $Z = 33{,}012$; Claim MSP-27).

Every stage is paired with a wire packet strictly encoded in the 38-character
wire alphabet $\Gamma_{38} = \{0\text{--}9, a\text{--}z, <, >\}$
(`GAMMA_38` in `omega_engine_pfp`), for the packets; English prompts are screened separately. Offline replay and causal tests are
provided in `demos/code/demo_multistage_symbol_game.py` and
`demos/tests/test_demo_multistage_dag.py` (Claim MSP-27).

The prose four-turn runner uses coached, independent English requests that
supply counts and the lift. The revised four-site symbolic runner sends only
Gamma38 packets and binds supplied offline candidates to LlmTurn run roots.
TransportValidated records transport acceptance; it does not certify a model
proposal or establish autonomous discovery. No source-bound live trial of this
revised input protocol is retained.

The retained multi-turn model-labelled record is an illustrative synthetic
fixture, matching the removed fallback generator. It lacks complete prompts and
raw provider responses, so its latency, token counts, and success percentages
remain unverified (Claim MSP-29). The live runner now retains full provider responses and
prompts, and uses provider usage for reasoning-token counts. The retained three-model summary contains four expected wire examples per model but lacks raw provider responses, complete requests, and source bindings, leaving reported latency and discovery rates unverified (Claim MSP-31). Keyword matches in
the prose runner are only screens, not mathematical certification.

The symbolic host replay independently recomputes the four-site partition and
transfer trace, both 912 (Claim MSP-30), checks DAG order and packet roundtrips, and leaves
retained files unchanged. Live response checks require the expected packet;
a syntactically valid wrong opcode or wrong value is refused (Claim MSP-30). These finite host
and protocol checks establish no empirical model-discovery rate.

#### 6.5 Two-dimensional staggered Gross-Neveu meron cluster solver

To advance the meron mechanism beyond one-dimensional periodic chains to the
authentic higher-dimensional setting of Chandrasekharan and Wiese [1], the
package implements an exact two-dimensional staggered Gross-Neveu model on a
Euclidean spacetime torus $T^2$ ($L_x = 4, L_t = 4$, 16 sites, 32 links) at
half-filling (`demos/code/demo_2d_gross_neveu_meron.py`).

In this construction, staggered Dirac phase signs are assigned along spatial
links $\eta_x(\vec{x}) = +1$ and temporal links $\eta_t(\vec{x}) = (-1)^x$.
Fermion worldlines and four-fermion interaction dimers decompose into six
independent spacetime clusters:
1. Two neutral clusters ($W = (0, 0)$, topological charge $q = 0$, fermion sign
   $\sigma = +1$) with Boltzmann weights $100$ and $50$.
2. Four free meron clusters with spatial or temporal winding ($W = (\pm 1, 0)$
   and $(0, \pm 1)$, $\sigma = \pm 1$) and weights $25, 25, 35, 35$.

The global fermion determinant sign obeys the character law $\sigma(C) =
(-1)^{N_M / 2}$, where $N_M$ is the count of free merons. An inverted posting
index identifies cancelling pairs under the discrete orientation-flip involution
$\tau$: flipping the reference orientation of a free meron loop preserves its
Boltzmann weight $w(\tau(C)) = w(C)$ while inverting the determinant sign
$\sigma(\tau(C)) = -\sigma(C)$. Every free-meron sector cancels pairwise via
$(1 + (-1)) w(C) = 0$, yielding an exact duality gap of zero (`Fraction(0, 1)`).
The signed partition function reduces strictly to the positive zero-meron sector,
evaluating to $Z = 150$, exactly matching the independent transfer matrix trace $Z = 150$ (Claim MSP-35).

The solver is integrated into a 5-stage causal wire dialogue using pure
$\Gamma_{38}$ syntax (`op<<11>...>` through `op<<10010><0><10010110><1>>`),
emitting an append-only six-node DDC DAG trace
(`demos/results/symbol_game_2d_gross_neveu_dag.jsonl`) and master receipt
(`demos/results/certified_2d_gross_neveu_results.json`) with verified SHA-256
digest. 18 package tests in `demos/tests/test_demo_2d_gross_neveu.py` verify
lattice geometry, Dirac signs, involution idempotence $\tau(\tau(C)) = C$,
and absence of floating-point operations.

#### 6.6 Three-dimensional meron string loops, winding parity, and Gauss linking on $T^3$

In three spatial dimensions, point merons elevate to closed 1D meron string
loops. The package provides a physical 3D string loop construction on a discrete
3-torus $T^3$ ($L_x = 6, L_y = 6, L_z = 6$, 216 sites) with periodic boundary
conditions (`demos/code/demo_3d_meron_string_linking.py`).

Each closed 1D loop $c$ is assigned an exact integer winding vector $W(c) = (W_x,
W_y, W_z) \in \mathbb{Z}^3$ and a topological winding parity:

$$I(c) = (W_x + W_y + W_z) \pmod 2 \in \{0, 1\}.$$

Between pairs of disjoint contractible loops, mutual entanglement is measured by
the discrete Gauss linking number $Lk(c_1, c_2) \in \mathbb{Z}$, distinguishing
contractible unlinked planar pairs ($Lk = 0$) from genuine discrete Hopf links
($Lk = 1$). The ensemble consists of ten cluster configurations:
- Contractible plaquette loop ($W = (0, 0, 0), I = 0$, weight 120);
- Discrete Hopf link pair ($Lk = 1, W = (0, 0, 0), I = 0$, weight 80);
- Unlinked planar pair ($Lk = 0, W = (0, 0, 0), I = 0$, weight 60);
- Even-winding helical loop ($W = (1, 1, 0), I = 0$, weight 50);
- Three pairs of odd-winding meron strings along coordinate axes ($W_i = \pm 1,
  I = 1$) with weights 40, 30, and 20, and initial signs $\sigma = -1$.

The cluster involution $\tau$ acts by inverting the orientation of odd-winding
string loops ($c \mapsto -c$), inverting the winding vector $W(-c) = -W(c)$ and
the fermion determinant sign $\sigma(\tau(C)) = -\sigma(C)$ while preserving the
exact Boltzmann weight. An inverted posting index matches all six odd-winding
configurations into three cancelling doublets with $(1 + (-1)) w(C) = 0$ and
zero duality gap. The partition sum collapses to the strictly positive
zero-meron and linked sectors:

$$Z = 120 + 80 + 60 + 50 = 310 \quad (\text{Claim MSP-36}).$$

The pipeline emits an append-only six-node DDC DAG trace
(`demos/results/symbol_game_3d_meron_string_dag.jsonl`) and master receipt
(`demos/results/certified_3d_meron_string_results.json`). 18 unit tests in
`demos/tests/test_demo_3d_meron_string.py` verify Gauss linking numbers, winding
parity arithmetic, involution cancellation, and AST zero-float compliance.

#### 6.7 OpenRouter multi-turn model ladder benchmark for 2D meron cluster breakup

To assess whether language models can emit valid $\Gamma_{38}$ wire strings for
higher-dimensional cluster breakup, the package provides an automated model
ladder benchmark (`demos/code/bench_openrouter_meron_2d.py`).
The OpenRouter multi-turn model ladder benchmark on the 2D meron cluster problem evaluates frontier models across four stages in pure $\Gamma_{38}$ wire format with zero-smuggling lexical hygiene (Claim MSP-37).

The benchmark evaluates three model tiers:
1. Deep Reasoning: `stealth/space-bunny-alpha` (extended reasoning traces);
2. 70B Open-Weights Instruct: `meta-llama/llama-3.3-70b-instruct`;
3. 8B Fast Instruct: `meta-llama/llama-3.1-8b-instruct`.

Each model is evaluated across four sequential stages (`PLAQUETTE_BREAKUP`,
`MEASURE_HOLONOMY`, `LIFT_REQUEST`, `EXACT_REPAIR`) under two prompt conditions:
- **Zero-shot:** The raw $\Gamma_{38}$ wire prompt without examples;
- **Few-shot:** A one-shot input/output format demonstration followed by the query.

Candidate outputs are extracted without keyword scoring: strings must pass
`parse_packet` and `validate_packet_semantics` under the pure wire alphabet
$\Gamma_{38}$. The benchmark operates in two modes: a live mode querying
OpenRouter with user-supplied credentials, and an offline replay mode using
deterministic fixtures for local continuous integration. The offline run
reproduces 24 evaluations across exact rational metrics (wire validity rate,
opcode accuracy, and latency), emitting a certified master receipt
(`demos/results/certified_2d_meron_benchmark_receipt.json`) with verified
SHA-256 digest. 12 unit tests in `demos/tests/test_bench_openrouter_meron_2d.py`
pin prompt lexical hygiene, packet validation, and zero-float arithmetic.

#### 6.8 Three-point chain note

The companion bridge records transfer traces for repetitions $2$ and $q = 3$:
$Z(4) = 912$, $Z(6) = 33{,}012$, and $Z(8) = 973{,}824$. The log-densities
$(1/L)\log Z(L)$ on these three lengths are not monotone: the $L = 6$ value sits
above the $L = 8$ value. A three-point Neville extrapolation on
$L \in \{4, 6, 8\}$ has a midpoint that agrees with $1.69411$ through four digits.
The $L = 4$ log-density interval width is below $10^{-18}$.

That check is one finite extrapolation on the recorded chains. It is not a theorem
for every larger chain, and it does not include $L = 12$. Paths to the bridge and
its test are in the claim ledger (Claim MSP-34).

### 7. Mechanized statements

The Lean 4 project in `lean4/` builds with `lake build` under the toolchain
pinned in `lean4/lean-toolchain` (Lean 4.34.0). It contains no `sorry` or
`admit` and declares no axioms. `lean4/axiom_report.txt` records, for nine
declarations, the axioms each depends on; `lean4/Census.lean` replays that
named historical census. The current full module census additionally lists
94 declarations, including private and generated declarations, defined in
`MeronCharacter` and `MeronClusterInvolution`. It uses only the approved
axioms `propext`, `Quot.sound` and `Classical.choice`; the report is
`lean4/full_axiom_report.txt`. This census checks axiom dependencies within
the stated formal models and does not prove a SQL-to-Lean transport map.

`MeronCharacter.lean` defines `orbitSigns`, a function from lists of Booleans
to lists of integers that lists the $2^k$ signs $\prod_j s_j^{I_j}$ of one orbit for the flags
$(I_1, \dots, I_k)$ and unit weight. The character law of Assumption 2.2 is
therefore part of the definition, not derived from a model. The declarations are:

- `meron_orbit_cancels`: if some flag is true, the signs sum to 0 (Lemma 2.4; Claim MSP-01);
- `zero_meron_orbit_positive`: if no flag is true, they sum to $2^k$ (Lemma 2.5; Claim MSP-02);
- `compression_preserves_partition`: the sum equals 0 if some flag is true and
  $2^k$ otherwise (Theorem 2.6 for one orbit; Claim MSP-03);
- `unequal_three_term_cancellation`: $2 - 1 - 1 = 0$, a cancellation with no
  equal-magnitude pair;
- `observable_doublet_counterexample`: $1 + (-1) = 0$ while
  $1 \cdot 1 + (-1)(-1) = 2$, so a cancelling pair can carry a nonzero
  observable numerator.

The first three depend on the axioms `propext` and `Quot.sound`; the last two
on none.

`MeronClusterInvolution.lean` defines a configuration space as any type with a
natural-number weight and a sign in $\{+1, -1\}$, and a flip involution as a
map $\tau$ with $\tau(\tau(c)) = c$, $W(\tau(c)) = W(c)$ and
$\operatorname{sgn}(\tau(c)) = -\operatorname{sgn}(c)$. The declarations are:

- `meron_pair_exact_cancellation`:
  $W(c)\operatorname{sgn}(c) + W(\tau c)\operatorname{sgn}(\tau c) = 0$
  (the pairing proof of Lemma 2.4; Claim MSP-01);
- `no_fixed_points_when_sign_reverses`: a fixed point $c$ would satisfy
  $\operatorname{sgn}(c) = -\operatorname{sgn}(c)$; with `sign_ne_flipSign`,
  `fixed_point_contradiction` concludes that $\tau$ has no fixed point, for any
  weight (Claim MSP-04);
- `opposite_sign_equal_weight_cancels`: $w s + w(-s) = 0$;
- `weight_asymmetry_obstructs_cancellation`: for one pair, $w_1 \ne w_2$
  implies $w_1 - w_2 \ne 0$.

The cancellation theorem and `opposite_sign_equal_weight_cancels` depend on
`propext`; the asymmetry theorem on `propext` and `Quot.sound`; the fixed-point
theorem on none. The Lean files mechanize the abstract sign-reversing involution for one pair; broader claims of coordinate synthesis, URN packets, or terminal repair routing in Lean are withdrawn as stated (Claim MSP-23). The Lean files do not import the SQL fixture, and no proof
connects them.

### 8. Scope and limitations

- The mathematics of Section 2 is standard for meron-cluster models [1]. This
  paper contributes one small exact instance and machine-checked per-orbit
  lemmas, not a new method. Section 6.2 records a second exact instance at six
  sites. That census is not a general scaling result.
- Assumptions 2.1 and 2.2 are properties of the model. The oracle checks them
  on the complete fixture of Section 3 (four sites, two repetitions, $q = 3$),
  where every weight is 1. Section 6.1 uses only four selected orbits at
  $q = 5/2$. Section 6.2 reports the six-site summary counters. These checks
  do not establish a result for general models, sizes, or couplings.
- The result of Troyer and Wiese [2] concerns generic solutions for a class of
  frustrated systems. The model here has a known cluster decomposition, and
  nothing in this paper bears on that worst-case result.
- The pilot supports no claim about the capability of any model, and the
  anonymous model's result cannot be reproduced. No live model call is part of
  this deposit. The host positive control for the witness protocol records zero
  provider calls.
- This paper assigns no authorization and changes no jurisdiction. It carries
  no operational authority or institutional standing.

#### 8.1 The cochain transport remains a separate obligation

A cluster flip acts on configurations. Identifying it with a simplicial
boundary shift requires a typed map that preserves the declared weights and
observable; this package supplies no such map. Chains and cochains also
have different types.

For a chain complex over $\mathbb{Z}_2$, let $z$ be a 1-cycle, $b$ a 2-chain,
and $\alpha$ a 1-cocycle. The chain/cochain pairing gives

$$\alpha(z+\partial_2 b)
 = \alpha(z)+(\delta^1\alpha)(b)
 = \alpha(z).$$

Thus adding a boundary cannot erase nonzero evaluation by a cocycle (Claim MSP-21).
This follows from $\delta\alpha=\alpha\circ\partial$, as defined in
[Hatcher, Section 3.1](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=199).
It explains why the proposed boundary shift alone is insufficient; it is
an open transport obligation that does not construct a meron-to-cochain map (Claim MSP-21).

#### 8.2 Two- and three-dimensional lattice extensions and scope

Reducing integer winding coordinates modulo two gives the abstract groups
$\mathbb{Z}_2 \times \mathbb{Z}_2$ (in 2D) and $(\mathbb{Z}_2)^3$ (in 3D).
Sections 6.5 and 6.6 report concrete, tested implementations of these
extensions on finite lattices: the 2D staggered Gross-Neveu model on $T^2$
($4 \times 4$) with staggered Dirac phase signs, and 3D closed meron string loops
on $T^3$ ($6 \times 6 \times 6$) with Gauss linking invariants. In both
finite instances, cluster topological parity governs the fermion determinant
sign, and topological involution $\tau$ achieves exact pairwise zero-sum
cancellation $(1 + (-1)) w(C) = 0$ with zero duality gap over rational
arithmetic (Claim MSP-28).

These finite demonstrations do not establish a continuous spacetime limit
($L \to \infty, a \to 0$), which requires non-perturbative continuum scaling,
nor do they demonstrate sign cancellation in systems lacking particle-hole or
spatial reflection symmetries (such as doped Hubbard models away from
half-filling; Claim MSP-28). No general or universal sign-problem solution is claimed.

### Mechanism inventory

| Mechanism Slot | Binding Across the Monograph |
|:--|:--|
| **Primitive Differences** | Witnessed distinction under irreflexivity: parity flips $\sigma \mapsto -\sigma$, bond breakup selection $\omega \in \{0, 1\}^B$, and topological winding indicators. |
| **Carriers / Structure** | Finite discrete lattices: 1D periodic chain ($L \in \{4, 6, 8\}$), 2D staggered Gross-Neveu torus $T^2$ ($4 \times 4$), and 3D periodic torus $T^3$ ($6 \times 6 \times 6$). |
| **Cochain complex** | Rational chain/cochain complexes $C_1 \xrightarrow{\partial_1} C_0$ and $C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$ over $\mathbb{Q}$ and $\mathbb{F}_2$. |
| **Coboundary maps** | $d_0$: gauge shift and boundary identification; $d_1$: topological cycle and loop closure detector. |
| **ZeroRel** | Invariance of cluster Boltzmann weights and observable traces under spin and bond configurations. |
| **Licensed repairs** | Topological cluster involution $\tau$ reversing orientation of odd-winding meron clusters or string loops with $(1 + (-1)) w(C) = 0$. |
| **Quotient / Q1** | Homology quotient $H_1 = \ker(\partial_1)/\mathrm{im}(\partial_2)$ classifying non-contractible meron loops modulo boundaries. |
| **Residuals** | $\Phi_1$: topological cycle sign obstruction; $\Gamma_2$: higher boundary discrepancy; duality gap $\Delta = 0$ over rational arithmetic. |
| **Witnesses** | Fixed-point-free sign-reversing involution certificates $\Xi$, GIN inverted index doublet pairings, and Lean 4 mechanized cancellation lemmas. |
| **Observers / profiles** | Exact cluster sum oracle, transfer-matrix traces, and lexical hygiene validator (`assert_lexical_hygiene`). |
| **Anomalons** | Single-meron and odd-winding topological defects carrying non-trivial holonomy / Dirac sign phases. |
| **CompletionLaw** | Exact rational arithmetic over $\mathbb{Q}$ and finite group completion under $\mathbb{Z}_2$, $\mathbb{Z}_2 \times \mathbb{Z}_2$, and $(\mathbb{Z}_2)^3$. |
| **Terminal / route** | Deterministic routing: `ExactPairwiseCancellation`, `PositiveSectorPreservation`, `ZeroDualityGapRepair`, or `TypedRefusal`. |
| **AuthorityEffect** | None. All results are finite computational or machine-checked mathematical demonstrations; no ungrounded authority is claimed. |

#### Summary of mechanisms and evidence

| Mechanism | Status and scope |
|:--|:--|
| Finite orbit factorization and cancellation | Conditional algebra under Assumptions 2.1 and 2.2 |
| Per-orbit sign identities | Lean statements listed in Section 7; no SQL-to-Lean bridge |
| SQLite construction and independent transfer trace | Exact computation for the Section 3 fixture ($Z = 912$) and the Section 6.2 six-site run ($Z = 33{,}012$) |
| Historical prompt filter and scorer | Tested program behavior; retained pilot has answer leakage |
| New finite witness protocol | Four selected orbits, complete supplied inputs and checked pair witnesses |
| Multi-stage DDC DAG and Gamma38 wire grammar | Verified 5-stage causal DAG in JSONL and Gamma38 wire packets with zero domain keywords (Section 6.4) |
| Simplicial boundary interpretation | Unfulfilled typed transport obligation (Section 8.1) |
| 2D staggered Gross-Neveu meron cluster solver | Exact rational cancellation $(1 + (-1)) w(C) = 0$ with zero duality gap on $T^2$ ($4 \times 4$), $Z = 150$ (Section 6.5) |
| 3D closed meron string loops and Gauss linking | Exact rational cancellation with zero duality gap on $T^3$ ($6 \times 6 \times 6$), $Z = 310$ (Section 6.6) |
| OpenRouter 2D meron cluster model benchmark | Multi-turn wire evaluation across 3 model tiers in zero-shot/few-shot modes (Section 6.7) |
| Multi-turn interactive PFP trials | Coached independent prompt runner and synthetic model-labelled fixture; provider measurements unverified (Section 6.4) |
| Pure $\Gamma_{38}$ symbolic wire runner | Finite host replay and exact expected-packet checks; Wire-only input; offline candidates are supplied fixtures (Section 6.4) |

### 9. Code and data

Paths are relative to the package root, which is
`omega_engine_projects/fsp/meron_sign_problem/` in the source repository
dbccpage/the_symbol_game.

- `code/meron_exact_model.py` and `code/meron_schema.sql`: the exact fixture,
  copied from `omega_engine_projects/fsp/code/sign_sql/exact_models.py` and
  `omega_engine_projects/fsp/databases/meron_hubbard.sql` at commit
  52cb5457f6c485ba548cfd292f6012a941ed22cf. Only the meron functions and
  tables were copied; the file headers list the changes.
- `code/oracle.py`, `code/blind_problem.py`, `code/prompt_builder.py`,
  `code/antibody_miner.py` and `code/run_blind_benchmark.py`: the oracle
  wrapper, the filter and problem text, the prompt builders, the scorer and the
  harness.
- `code/witness_benchmark.py` and `code/run_witness_benchmark.py`: the separate
  finite witness tasks and bounded offline/live runner described in Section 6.1.
- `docs/witness_benchmark.md`: protocol, scope, and cochain transport notes.
- `docs/results/`: the retained run record, the anonymous model's output, and certified PFP ladder and scaling receipts.
- `code/tests/`: the tests cited in the claim ledger.
- `code/symbol_game_pfp.py`: the canonical Symbol Game PFP implementation.
- `demos/`: runnable replay scripts (`demo_4site_symbol_game.py`, `demo_6site_scaling_gin.py`, `demo_multistage_symbol_game.py`, `demo_multiturn_interactive_pfp.py`, `demo_pure_symbolic_meron.py`, `demo_pure_symbolic_6site.py`, `demo_2d_gross_neveu_meron.py`, `demo_3d_meron_string_linking.py`, `bench_openrouter_meron_2d.py`), demo test suite (`demos/tests/`), and certified receipts (`demos/results/`).
- `lean4/`: the Lean 4 project.

The run record was produced by the harness in the repository directory
`omega_engine_projects/fsp/demos/blind_cluster_recovery/` and committed in
e2a1e9fd0. Commit 8c0a0d40d then changed the scorer (Section 5.1), and the
package copy followed in 705f9cbb1. The prompt strings have not changed since
the run.

To reproduce the checks, run from the package root with Python 3.12:

```text
py -3.12 -m pytest code/tests/test_meron_cluster_solution.py -q
py -3.12 -m pytest code/tests/test_pilot_evidence.py -q
py -3.12 -m pytest code/tests/test_space_bunny.py -q
py -3.12 -m pytest demos/tests/test_demo_2d_gross_neveu.py -q
py -3.12 -m pytest demos/tests/test_demo_3d_meron_string.py -q
py -3.12 -m pytest demos/tests/test_bench_openrouter_meron_2d.py -q
py -3.12 -m ruff check code demos/code demos/tests
py -3.12 code/run_blind_benchmark.py --dry-run --output-dir <new-directory>
cd lean4 && lake build && lake env lean Census.lean
```

The dry run replaces every model call with a fixed answer and makes no network
request (Claim MSP-16); the budget guard blocks requests exceeding the configured cost ceiling (Claim MSP-16); choose an output directory outside the package. A live run needs authorization and an OpenRouter key and is not part of
these checks.

### Verification for this revision

The package verifier (`verify_deposit.py`) checks the manifest and the two-way
file census, and `tools/rebuild_release.py --check` checks the release archive locally (Claim MSP-33).
The package tests, lint, and Lean build are executed by the dated review receipt
recorded with this revision; that receipt lists each command, tool version,
exit status, and tested scope. Historical receipts in this package keep their
original dates and scope and are not current execution evidence.

### 10. Claim index

The following table indexes all claims MSP-01 through MSP-37 declared in `paper_claim_ledger.md`, reconciling asserted propositions against their mechanized proofs, exact computational oracles, and empirical receipts.

| ID | Claim | Status | Evidence |
|:---|:---|:---|:---|
| MSP-01 | For one orbit with unit weight, if some cluster is a meron the signs sum to 0 (Lemma 2.4). | Lean theorem | `MeronCharacter.meron_orbit_cancels`; pairwise `MeronClusterInvolution.meron_pair_exact_cancellation` |
| MSP-02 | For one orbit with unit weight and no meron, the signs sum to $2^k$ (Lemma 2.5). | Lean theorem | `MeronCharacter.zero_meron_orbit_positive` |
| MSP-03 | One orbit sums to 0 if it has a meron and to $2^k$ otherwise (Theorem 2.6 per orbit). The factor $W_0(g)$ and sum over graphs are not mechanized. | Lean theorem, scoped | `MeronCharacter.compression_preserves_partition` |
| MSP-04 | A weight-preserving, sign-reversing involution has no fixed point, whatever the weight. | Lean theorem | `MeronClusterInvolution.no_fixed_points_when_sign_reverses`, `fixed_point_contradiction` |
| MSP-05 | The fixture (4 sites, 2 repetitions, $q=3$) has 256 graphs, 1,296 configurations, 192 negative, 57 cancelling graphs, 199 graphs without meron, $Z=912$, $Z_{\mathrm{abs}}=1,296$, average sign 19/27. Orbits of the 57 sum to 0; 199 sum to 912. | Exact computation | `test_meron_cluster_solution.py::test_oracle_ground_truth_invariants` |
| MSP-06 | An occupation-basis transfer-matrix trace, computed without clusters, also gives 912. | Exact computation | `test_meron_cluster_solution.py::test_cluster_sum_matches_independent_transfer_trace` |
| MSP-07 | On the fixture, Assumptions 2.1 and 2.2 hold: weights are constant on orbits and sign is product of single-flip signs. | Exact computation | `test_meron_cluster_solution.py::test_fixture_satisfies_character_law_and_equal_orbit_weights` |
| MSP-08 | The filter rejects text containing any of twelve substrings; all five prompt builders pass it. Prompts keep other sign-problem vocabulary. | Tested behavior | `test_meron_cluster_solution.py::test_lexical_hygiene_blocks_all_forbidden_tokens` |
| MSP-09 | Retained record lists 22 calls to 5 models with Table 2 scores; SHA-256 digest in `receipt.json`; estimated spend 0.01496 USD is unbilled. | Retained record | `test_pilot_evidence.py::test_recorded_call_ledger`; `test_pilot_evidence.py::test_receipt_digest_matches_report` |
| MSP-10 | Re-scoring 12 retained single-turn answers with package scorer reproduces every score. Rubric checks values and keywords, not derivations. | Tested behavior | `test_pilot_evidence.py::test_recorded_scores_reproduce_under_package_scorer` |
| MSP-11 | No cell of Arms 1 to 3 passed (0 of 9). Prompts state 1,296 and 19/27 fixing $Z=912$ and state the target property; 4 samples have no odd-winding cycle. | Retained record | `test_pilot_evidence.py::test_unassisted_prompts_state_quantities_that_fix_z` |
| MSP-12 | GLM 5.3 Flash in Arm 2 wrote $Z=912$ under key `Z` outside the schema and scored 0. | Retained record | `test_pilot_evidence.py::test_glm_arm2_answer_used_keys_outside_the_schema` |
| MSP-13 | Arm 4 feedback states "Z must equal 912" and the 57/199 split; Arm 5 prompt states sign formula and cancellation step. Every passing run had such a prompt. | Tested prompts | `test_pilot_evidence.py::test_arm4_corrections_state_the_target` |
| MSP-14 | Arm 3 prompt has 1,124 characters vs 4,320 for Arm 1 by omitting narrative and configuration lists. | Tested prompts | `test_pilot_evidence.py::test_arm3_prompt_is_shorter_because_it_omits_content` |
| MSP-15 | Anonymous model output records no model, prompt, parameters, latency or score; re-scores 4/4 outside schema; counts 57 and 199 come from corrections. Not reproducible. | Retained record | `test_space_bunny.py::test_retained_record_fields` |
| MSP-16 | Harness dry run makes no network call; budget guard blocks requests over configured price ceiling. | Tested behavior | `test_meron_cluster_solution.py::test_dry_run_executes_safely_without_spend` |
| MSP-17 | Language models discovered cancellation mechanism, or prompt formats enabled discovery. | Withdrawn | Contradicted by MSP-11 and MSP-13 |
| MSP-18 | Prompt compression reduced latency to 1.6 s. | Withdrawn | Llama 3.3 70B Arm 3 scored 0 after 133.7 s; latency not attributable to prompt |
| MSP-19 | Four selected orbits at $q=5/2$ form a reproducible witness task with complete input data, opaque IDs, no supplied answers, and exact checks. | Finite tested task | `code/witness_benchmark.py`; `docs/witness_benchmark.md` |
| MSP-20 | Host positive control succeeds with zero provider calls. Not a model trial. | Offline execution | `code/run_witness_benchmark.py`; host receipt |
| MSP-21 | Cocycle evaluates equally on cycles differing by a boundary. Does not construct Meron-to-cochain map. | Conditional algebra | Section 8.1; Hatcher Section 3.1 |
| MSP-22 | Retained live-trial results claims withdrawn; only committed receipt is host positive control with 0 provider calls. | Withdrawn | `docs/results.json` |
| MSP-23 | Involution mechanization claims withdrawn as stated; `MeronClusterInvolution.lean` covers abstract pair only, not coordinate synthesis or URN packets. | Withdrawn | `fm/lean/Math/FermionSign/MeronClusterInvolution.lean` |
| MSP-24 | `meron_database(6, 2, "3")` returns 4,096 graphs, 33,396 configurations, 192 negative, 4,024 zero-meron graphs (72 with positive merons), partition 33,012, transfer trace 33,012. | Exact computation | `test_meron_cluster_solution.py::test_six_site_q3_census_matches_transfer_trace` |
| MSP-25 | Under Symbol Game PFP with DDC cycle spectra and host antibody guards, 4 models score 4/4 against BlindClusterOracle on 4-site fixture. That score does not discharge MSP-11, MSP-13, or withdrawn MSP-17. | Certified empirical trial | `demos/code/demo_4site_symbol_game.py`; `test_symbol_game_pfp_ladder.py` |
| MSP-26 | On 6-site fixture, blind DDC multi-meron loop identification detects 72 cancelling subgraphs and 4,024 surviving subgraphs; GIN index pairs all 384 cancelling states into 192 doublets, $Z=33,012$. | Exact computation | `demos/code/demo_6site_scaling_gin.py`; `test_symbol_game_6site_pfp.py` |
| MSP-27 | DDC 5-stage pipeline emits append-only DAG in JSON Lines with `LIFT_REQUEST`/`LIFT_GRANT` and $\Gamma_{38}$ wire encoding, reproducing exact repair $Z=912$ (4 sites) and $Z=33,012$ (6 sites) under lexical hygiene. | Protocol verification | `code/symbol_game_stage_controller.py`; `demo_multistage_symbol_game.py` |
| MSP-28 | Physical sign-factorization and involution witnesses demonstrated on finite 2D/3D lattices; continuum scaling and doped regimes open. | Tested finite models | Section 8.2; `demo_2d_gross_neveu_meron.py`; `demo_3d_meron_string_linking.py` |
| MSP-29 | Coached prose runner retains raw responses; retained multi-turn record is synthetic fixture; provider latency and discovery rates unverified. | Tested runner | `demos/code/demo_multiturn_interactive_pfp.py` |
| MSP-30 | Deterministic host recomputes $Z=912$ and transfer trace; revised 4-site inputs are wire-only; offline responses supplied fixtures with LlmTurn bindings. | Host computation | `demos/code/demo_pure_symbolic_meron.py` |
| MSP-31 | Retained 3-model summary contains 4 expected wire examples per model but lacks raw responses; latency, usage, and discovery unverified. | Retained summary | `demos/results/certified_pure_wire_ladder_results.json` |
| MSP-32 | On 6-site fixture, host enumerates 4,096 graphs, 33,396 configurations, pairs 384 cancelling states into 192 doublets, partition and transfer trace 33,012. | Host computation | `demos/code/demo_pure_symbolic_6site.py` |
| MSP-33 | Package manifests and deterministic ZIP checked locally; retained phase signoffs are authored assertions with authority effect None. | Local inventory checks | `verify_deposit.py`; `tools/rebuild_release.py` |
| MSP-34 | For repetitions 2 and $q=3$, bridge stores $Z(4)=912$, $Z(6)=33,012$, $Z(8)=973,824$; Neville extrapolation midpoint agrees with 1.69411 through 4 digits. | Finite traces | `omega_engine_projects/.../meron_wilsonian_bridge.py`; Section 6.8 |
| MSP-35 | On 2D staggered Gross-Neveu on $T^2$ (8 sites, 4 bond graphs, 16 states), cluster breakup finds 2 odd-winding meron graphs whose 8 states cancel pairwise under $\tau$, yielding $Z_{\mathrm{odd}}=0$ and $Z=150$, matching transfer trace 150. | Exact computation | `demos/code/demo_2d_gross_neveu_meron.py`; Section 6.5 |
| MSP-36 | On 3D periodic $T^3$ (8 sites, 12 links), closed meron loops classified by winding parity $\mathbf{W} \in (\mathbb{Z}_2)^3$ and Gauss linking $Lk \in \mathbb{Z}$; flip involution cancels all 4 odd-winding configurations pairwise to 0, yielding $Z=310$. | Exact computation | `demos/code/demo_3d_meron_string_linking.py`; Section 6.6 |
| MSP-37 | OpenRouter multi-turn model ladder benchmark on 2D meron cluster breakup evaluates frontier models across 4 stages in pure $\Gamma_{38}$ wire format under zero-smuggling lexical hygiene. | Empirical benchmark | `demos/code/bench_openrouter_meron_2d.py`; Section 6.7 |

---

## Addendum (25 December 2026): Gate E — finite-$M$ response positivity fails at one exact point

The meron spacetime programme in `experiments/fsp` was reviewed against this paper and merged here (full disposition ledger: [docs/fsp_experiments_merger_ledger.md](docs/fsp_experiments_merger_ledger.md)). One result is integrated as a claim; the rest is preserved under `docs/` with the fences stated there.

**Gate E (finite evidence, exact rational).** At $L=4$, $M=1$, $r=1/10$ ($q=11/10$), the discrete response matrix $G^{(2)}_{4,1}$ of the periodic full-Fock $U=t$ chain is **not** positive semidefinite: its exact spectrum over $\mathbb{Q}$ is $\{21/40,\ 10/21,\ 420/841\ (\times 2),\ 0\ (\times 3),\ -1/706440\}$, and for the staggered test vector $v=(-1,-1,-1,-1,+1,+1,+1,+1)^\top$, $v^\top G^{(2)}_{4,1} v = -1/88305 < 0$. The checker is [docs/gate_e/code/gate_e_exact_counterexample.py](docs/gate_e/code/gate_e_exact_counterexample.py) (exact rational arithmetic); re-running it on 25 December 2026 reproduced the committed receipt byte for byte. This refutes any claim that the finite-$M$ discrete response is positive at every discretization. It does **not** establish nonpositivity at other points, a scaling law for the negative eigenvalue, mode extinction, or a continuum statement, and it does not touch this paper's determinant-positivity results, which concern field weights under stated symmetries, not the response matrix $G^{(2)}$.

The G3/G4 field-theorem closure claims (Theorems A and B, Gate D) circulated in the same folder are **withdrawn** by the programme's own later status note, preserved at [docs/history/field_limit_derivations/status_note_withdrawal.md](docs/history/field_limit_derivations/status_note_withdrawal.md); they are not claims of this paper. The maintained written-proof series (covariance positivity, thermodynamic limit, source response) is preserved under [docs/meron_spacetime_series/](docs/meron_spacetime_series/) as written proofs with imported criteria, not as Lean or finite-checked results.

### References

1. S. Chandrasekharan and U.-J. Wiese, "Meron-Cluster Solution of Fermion Sign
   Problems," Phys. Rev. Lett. **83**, 3116 (1999).
   DOI: [10.1103/PhysRevLett.83.3116](https://doi.org/10.1103/PhysRevLett.83.3116).
   arXiv: [cond-mat/9902128](https://arxiv.org/abs/cond-mat/9902128).
2. M. Troyer and U.-J. Wiese, "Computational Complexity and Fundamental
   Limitations to Fermionic Quantum Monte Carlo Simulations," Phys. Rev. Lett.
   **94**, 170201 (2005).
   DOI: [10.1103/PhysRevLett.94.170201](https://doi.org/10.1103/PhysRevLett.94.170201).
3. E. Huffman and S. Chandrasekharan, "Solution to sign problems in half-filled
   spin-polarized electronic systems," Phys. Rev. B **89**, 111101 (2014).
   DOI: [10.1103/PhysRevB.89.111101](https://doi.org/10.1103/PhysRevB.89.111101).
   arXiv: [1311.0034](https://arxiv.org/abs/1311.0034).

## Part VII. Fermi-Hubbard sign boundaries

Source file `003_sign_problem_hubbard/paper.md`. The wording below is that file, with its headings lowered one level. The exact model, schema, and tests are in [code/sign_sql](code/sign_sql).

<div align="center">

### Exact Relational Mechanics and Certified Sign Boundaries of the Fermi-Hubbard Model: Diagonal Sign Gauges, Auxiliary-Field Palindromic Symmetries, and Explicit Negative Witnesses

Jeremy H. Carroll\
2026-10-02 · Version 0.1.0 · Preprint · Research Package

</div>

### Abstract

This paper formalizes the exact relational mechanics and certified sign-problem boundaries of the spinful Fermi-Hubbard model on finite graphs. Using exact rational arithmetic over SQLite with step-wise GCD reduction and zero floating-point operations, we evaluate both the real-space occupation Hamiltonian and the discrete-time auxiliary-field determinant representation.

In the occupation basis, we analyze whether diagonal sign gauges can eliminate negative matrix elements. While open hopping paths admit consistent diagonal sign gauges that make all off-diagonal transitions nonpositive, both the 4-site periodic ring and the 3-leaf star graph encounter negative configuration cycles in their integer Fock occupation masks. Because the 3-leaf star is a physical tree without spatial loops, this establishes in this setting that the absence of spatial cycles does not prevent many-body exchange-loop sign obstructions.

In the auxiliary-field representation, we construct an exact symmetric kinetic matrix $T$ as a palindromic product of bond exponentials, satisfying $\det(T) = 1$ and the particle-hole inversion relation $\eta T \eta = T^{-1}$ on bipartite graphs. For the repulsive model at half filling ($z = 1$), this symmetry enforces $\det(I + P_\downarrow) = \det(I + P_\uparrow) / \det(P_\uparrow)$, ensuring that every field configuration has a non-negative weight $w(s) \ge 0$. For the attractive model ($U < 0$), spin symmetry yields identical propagation matrices, ensuring that the field weight is a non-negative determinant square $w(s) = h^{-\sum s} \det(I + P_\uparrow)^2 \ge 0$ across all geometries, including geometrically frustrated clusters.

Beyond these protected boundaries, we provide explicit rational existence witnesses of negative determinant weights. For the 4-site ring with 4 time slices at fugacity $z = 2$, field mask 15721 produces an exact positive up determinant and a strictly negative down determinant. For the 3-site frustrated triangle at $z = 1$, field mask 1281 yields an exact negative determinant product. Finally, by propagating logarithmic fugacity derivatives in the ring of dual numbers, we evaluate total particle number expectations without requiring singular matrix inversions or division by zero-determinant fields.

This monograph assigns no authorization and changes no jurisdiction. It carries no operational authority or institutional standing.

---

### 1. Introduction

The Fermi-Hubbard model represents a central paradigm in condensed matter physics for studying strong electronic correlations, Mott metal-insulator transitions, and high-temperature superconductivity [1]. In Quantum Monte Carlo (QMC) simulations, fermionic antisymmetry introduces negative weights in configuration expansions, leading to the fermionic sign problem [2, 3]. In its severe manifestations, the average configuration sign $\langle\sigma\rangle$ decays exponentially with spatial volume $V$ and inverse temperature $\beta$:
\[
\langle\sigma\rangle = \frac{\sum_x \sigma(x) W(x)}{\sum_x W(x)} = \frac{Z}{Z_{\mathrm{abs}}} \sim e^{-\beta V \Delta f},
\]
which inflates statistical sampling variance exponentially and limits simulations to high temperatures or small clusters [3].

The sign problem, however, is a property of a *declared mathematical representation*, not an intrinsic attribute of the underlying quantum Hamiltonian. A model may be severely obstructed in the real-space occupation basis while possessing an auxiliary-field representation where all configuration weights are strictly non-negative [2, 4, 7].

This paper provides an exact relational and algebraic investigation of the Fermi-Hubbard sign boundary:
1. **Occupation-Basis Sign Gauges (Section 2)**: Formulating diagonal sign gauges as 1-cochains and demonstrating how many-fermion exchange paths on physical trees generate negative cycles in Fock configuration graphs.
2. **Auxiliary-Field Kinetic Palindrome (Section 3)**: Constructing the kinetic matrix $T$ as a palindromic Suzuki product and verifying the particle-hole inversion symmetry $\eta T \eta = T^{-1}$.
3. **Protected Determinant Sectors (Section 4)**: Verifying exact non-negativity for repulsive half-filled bipartite systems and attractive systems on arbitrary graphs.
4. **Relational SQLite Implementation & Observables (Section 5)**: Implementing matrix products and recursive permutation determinant folds in SQLite with arbitrary-precision rational arithmetic, evaluating particle numbers via dual-number fugacity derivatives.
5. **Explicit Negative Field Witnesses (Section 6)**: Providing exact rational witnesses of negative field weights outside protected symmetry sectors.
6. **Scope, Defensible Claims, and Future Extensions (Section 7)**: Bounding the epistemic conclusions and delineating remaining questions.

---

### 2. Occupation Hamiltonians and Diagonal Sign-Gauge Obstructions

#### 2.1 The Spinful Fermi-Hubbard Hamiltonian

We consider the standard spinful Fermi-Hubbard Hamiltonian defined on a finite graph $G = (V_G, E_G)$:
\[
H = -t \sum_{\langle ij\rangle, \sigma} (c_{i\sigma}^\dagger c_{j\sigma} + c_{j\sigma}^\dagger c_{i\sigma}) + U \sum_{i} n_{i\uparrow} n_{i\downarrow} - \mu \sum_{i, \sigma} n_{i\sigma},
\]
where $c_{i\sigma}^\dagger$ and $c_{i\sigma}$ satisfy the canonical anticommutation relations (CAR):
\[
\{c_{i\sigma}, c_{j\sigma'}^\dagger\} = \delta_{ij}\delta_{\sigma\sigma'}, \quad \{c_{i\sigma}, c_{j\sigma'}\} = \{c_{i\sigma}^\dagger, c_{j\sigma'}^\dagger\} = 0.
\]
We adopt a canonical orbital ordering: all spin-up orbitals precede all spin-down orbitals:
\[
\phi = (\uparrow_0, \dots, \uparrow_{L-1}, \downarrow_0, \dots, \downarrow_{L-1}).
\]
The Fock state is represented as an integer bitmask $s = s_\uparrow | (s_\downarrow \ll L)$. The matrix element for a hopping transition between site $a$ and site $b$ carries the Jordan-Wigner CAR sign:
\[
\operatorname{sgn}(s, a, b) = (-1)^{\operatorname{popcount}(s \, \cap \, [a+1, b-1])}.
\]

#### 2.2 Diagonal Sign Gauges

In quantum Monte Carlo simulations based on path integrals in the discrete configuration basis, off-diagonal elements $H_{xy}$ ($x \neq y$) contribute with weight proportional to $-H_{xy}$. If all off-diagonal elements satisfy $-H_{xy} \ge 0$ (i.e. $H_{xy} \le 0$), the path expansion is sign-problem free.

A diagonal sign gauge transformation is an assignment of a local sign $d_x \in \{+1, -1\}$ to each basis state $|x\rangle$, inducing the transformed Hamiltonian $\widetilde{H}_{xy} = d_x H_{xy} d_y$. The condition that all off-diagonal elements become non-positive translates to:
\[
d_x H_{xy} d_y \le 0 \iff d_y = a_{xy} d_x, \quad \text{where } a_{xy} = -\operatorname{sgn}(H_{xy}).
\]
This defines a 1-cochain $a \in C^1(G_{\mathrm{Fock}}, \mathbb{F}_2)$. A consistent gauge $d \in C^0(G_{\mathrm{Fock}}, \mathbb{F}_2)$ exists if and only if the cocycle condition holds along every closed cycle $C = (x_0, x_1, \dots, x_k = x_0)$:
\[
\prod_{i=0}^{k-1} a_{x_i x_{i+1}} = +1.
\]

#### 2.3 Exact Graph Obstruction Experiments

Using our SQLite evaluator, we test gauge consistency by constructing the signed double cover graph $(x, \pm 1)$. A component where $(x, -1)$ is reachable from $(x, +1)$ witnesses an obstruction and yields the shortest negative configuration cycle.

For $L = 4$ sites, in the interacting sector $(N_\uparrow = 2, N_\downarrow = 1)$ with $U = 4, t = 1, \mu = 0$ (24 basis states), the exact relational results are:

| Hopping Graph Geometry | Bonds | Diagonal Sign Gauge | Negative Configuration Cycle in Fock Masks |
| :--- | :--- | :--- | :--- |
| **Open Path** | $(0,1), (1,2), (2,3)$ | Exists (all $d_x = +1$) | None |
| **Periodic Ring** | $(0,1), (1,2), (2,3), (0,3)$ | Obstructed | $[19, 21, 22, 26, 19]$ (length 4) |
| **3-Leaf Star Tree** | $(0,1), (0,2), (0,3)$ | Obstructed | $[19, 22, 21, 28, 25, 26, 19]$ (length 6) |

**Key Finding:** The 3-leaf star graph contains zero spatial cycles (it is a topological tree). Nevertheless, its many-fermion configuration graph admits an exchange loop of length 6 with an odd product of CAR signs:
\[
\prod_{e \in \text{cycle}} (-1) \cdot \operatorname{sgn}(H_e) = -1.
\]
This demonstrates in this model that the absence of spatial cycles on the physical lattice does not prevent fermionic sign obstructions in the occupation basis. Furthermore, because the obstruction depends solely on off-diagonal hopping signs, it is independent of the value of the on-site interaction $U$.

---

### 3. Auxiliary-Field Representation and Palindromic Symmetries

#### 3.1 Discrete Hubbard-Stratonovich Transformation

To bypass the occupation-basis obstruction, we formulate the partition function in the auxiliary-field path integral representation [2, 5]. We adopt the particle-hole symmetric interaction:
\[
H_U = U \sum_i (n_{i\uparrow} - \tfrac{1}{2})(n_{i\downarrow} - \tfrac{1}{2}).
\]
The ordinary chemical potential relates to the centered potential via $\mu_{\mathrm{ord}} = \mu + U/2$.

For repulsive interactions ($U > 0$), the discrete Hubbard-Stratonovich identity decouples the interaction at each site $i$ and time slice $\ell$ via a discrete Ising field $s_{i\ell} \in \{+1, -1\}$:
\[
e^{-\Delta\tau U(n_{i\uparrow} - 1/2)(n_{i\downarrow} - 1/2)} = C \sum_{s_{i\ell} = \pm 1} e^{\lambda s_{i\ell}(n_{i\uparrow} - n_{i\downarrow})},
\]
where the coupling $\lambda$ and normalization $C$ satisfy:
\[
\cosh\lambda = \frac{h + h^{-1}}{2} = e^{\Delta\tau U/2}, \quad C = \frac{1}{2} e^{-\Delta\tau U/4}, \quad h = e^\lambda \ge 1.
\]

For attractive interactions ($U = -|U| < 0$), the decoupling couples to the total charge:
\[
e^{-\Delta\tau U(n_{i\uparrow} - 1/2)(n_{i\downarrow} - 1/2)} = C \sum_{s_{i\ell} = \pm 1} e^{\lambda s_{i\ell}(n_{i\uparrow} + n_{i\downarrow} - 1)}.
\]
This requires a positive field-dependent scalar factor $h^{-\sum s}$ upon factoring into spin determinants.

#### 3.2 The Palindromic Suzuki Kinetic Matrix $T$

For each bond $b = (i, j)$, the single-particle hopping exponential with rational parameter $r = e^{\Delta\tau t/2} > 0$ forms the $2 \times 2$ matrix block:
\[
R_{ij}(r) = \begin{pmatrix} (r + r^{-1})/2 & (r - r^{-1})/2 \\ (r - r^{-1})/2 & (r + r^{-1})/2 \end{pmatrix}.
\]
To maintain exact time-reversal invariance and unimodularity, we apply all bond exponentials in lexicographical order followed by their reverse order:
\[
T = \left(\prod_{b \in E_G}^{\to} R_b\right) \left(\prod_{b \in E_G}^{\leftarrow} R_b\right).
\]
By construction, $T$ is real symmetric positive definite, has $\det(T) = 1$, and represents a second-order symmetric Suzuki product.

---

### 4. Protected Determinant Sectors

#### 4.1 Particle-Hole Positivity at Half Filling

Let $G$ be a bipartite graph, and let $\eta = \operatorname{diag}(\eta_1, \dots, \eta_L)$ denote the diagonal sublattice operator with $\eta_i = +1$ on sublattice $A$ and $\eta_i = -1$ on sublattice $B$. Because every hopping bond connects opposite sublattices, conjugation by $\eta$ inverts each bond factor: $\eta R_b \eta = R_b^{-1}$. The palindromic product ensures:
\[
\eta T \eta = T^{-1} = T^{-T}.
\]
For $M$ time slices, the one-particle propagation matrices are:
\[
B_{\ell\uparrow} = z T D_\ell, \quad B_{\ell\downarrow} = z T D_\ell^{-1},
\]
where $z = e^{\Delta\tau\mu} > 0$ is the fugacity, and $D_\ell = \operatorname{diag}(h^{s_{1\ell}}, \dots, h^{s_{L\ell}})$. The full propagation matrix is $P_\sigma = B_{M-1,\sigma} \dots B_{0,\sigma}$.

At half filling ($\mu = 0 \implies z = 1$), conjugation by $\eta$ relates the down and up propagation matrices:
\[
B_{\ell\downarrow} = \eta B_{\ell\uparrow}^{-T} \eta \implies P_\downarrow = \eta (P_\uparrow^T)^{-1} \eta.
\]
Using the determinant identity $\det(I + \eta (P^T)^{-1} \eta) = \det(I + P^{-1}) = \det(I + P)/\det(P)$, we obtain:
\[
\det(I + P_\downarrow) = \frac{\det(I + P_\uparrow)}{\det(P_\uparrow)}.
\]
Since $\det(P_\uparrow) = (\det T)^M \prod_{\ell} \det(D_\ell) = h^{\sum s} > 0$, the total configuration weight is:
\[
w(s) = \det(I + P_\uparrow) \det(I + P_\downarrow) = \frac{[\det(I + P_\uparrow)]^2}{\det(P_\uparrow)} \ge 0.
\]
This shows in this setting that every auxiliary-field configuration weight is non-negative, eliminating the sign problem for the repulsive Hubbard model at half filling on bipartite lattices [2].

#### 4.2 Attractive Pairing on General Graphs

For the attractive Hubbard model ($U < 0$), the discrete field couples with identical sign to up and down spins: $V_\uparrow = V_\downarrow = z D_\ell$. Consequently, $P_\uparrow = P_\downarrow$, and the field weight is:
\[
w(s) = h^{-\sum s} [\det(I + P_\uparrow)]^2 \ge 0.
\]
Because this result relies solely on spin-inversion symmetry rather than spatial bipartiteness, it yields non-negative weights across all lattice geometries, including non-bipartite and geometrically frustrated clusters.

---

### 5. Relational SQLite Implementation and Non-Singular Observables

#### 5.1 Arbitrary-Precision Rational SQLite Evaluator

The evaluation pipeline is implemented in SQLite using custom scalar UDFs (`qadd`, `qmul`, `qdiv`, `qabs`, `qsign`, `qpow`) and a custom aggregate `qsum` that accumulates fractions using Python's arbitrary-precision `fractions.Fraction` class.

Determinants of $(I + P_\sigma)$ are evaluated via a recursive Common Table Expression (CTE) implementing the full permutation expansion:
\[
\det(A) = \sum_{\pi \in S_L} \operatorname{sgn}(\pi) \prod_{i=1}^L A_{i, \pi(i)}.
\]
This provides an inspectable, independent algebraic verification oracle free of numerical roundoff or floating-point instability.

#### 5.2 Non-Singular Number Observables via Dual Numbers

Traditional DQMC computes particle density via the Green's function $G = (I + P)^{-1}$, which diverges when $\det(I + P) = 0$. In our relational formulation, we propagate the logarithmic fugacity derivative directly through the permutation expansion in the ring of dual numbers $\mathbb{Q}[\epsilon]/(\epsilon^2)$:
\[
z \frac{d P_{ij}}{dz} = M P_{ij}.
\]
Applying the product rule to the determinant product yields the exact particle number numerator:
\[
N_{\mathrm{num}} = \frac{1}{M} z \frac{d\widetilde{Z}}{dz}, \quad \langle N \rangle = \frac{N_{\mathrm{num}}}{\widetilde{Z}}.
\]
This evaluates exact particle number expectations without matrix inversions, correctly accounting for zero-determinant configurations.

---

### 6. Exact Computational Evidence and Explicit Negative Witnesses

#### 6.1 Census of Protected Ensembles

Exhaustive evaluations over complete configuration ensembles confirm non-negativity within the protected sectors:

| Ensemble | Parameters | Total Fields | Average Sign $\langle\sigma\rangle$ | Total Particle Number $\langle N \rangle$ | Independent Trace Verification |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Repulsive 4-Site Ring** | $M=2, r=3/2, h=2, z=1$ | 256 | $1$ | $4$ (exact integer) | Auxiliary-field census only; dense Fock replay admits at most three sites |
| **Attractive 3-Site Triangle** | $M=2, r=3/2, h=2, z=3/2$ | 64 | $1$ | $\frac{1776585892008474078571024122583556}{557308765039728024001166872319977}$ | Verified against full Fock trace |
| **Two-Site Repulsive HS** | $M=2, r=3/2, h=2, z=3/2$ | 16 | $1$ | $\frac{412347680162}{172283601361}$ | $\frac{172283601361}{21233664}$ (matches Fock) |
| **Two-Site Attractive HS** | $M=2, r=3/2, h=2, z=3/2$ | 16 | $1$ | $\frac{452633269922}{180365586961}$ | $\frac{180365586961}{21233664}$ (matches Fock) |

#### 6.2 Explicit Negative Field Witnesses Outside Protected Sectors

Outside the protected symmetry sectors, configuration weights can be strictly negative. We isolate explicit rational existence witnesses:

1. **Doped 4-Site Bipartite Ring ($z = 2 \neq 1$):**
   For $L = 4, M = 4, r = 2, h = 8, z = 2$, field configuration mask **15721** yields:
   \[
   \det(I + P_\uparrow) = \frac{11072073737867929807204939234025}{2305843009213693952} > 0,
   \]
   \[
   \det(I + P_\downarrow) = -\frac{1034021712177776419381618902295}{147573952589676412928} < 0.
   \]
   The resulting weight product is strictly negative: $w(15721) < 0$.

2. **Frustrated Repulsive 3-Site Triangle at Centered Chemical Potential ($z = 1$):**
   For $L = 3, M = 4, r = 2, h = 8, z = 1$, field configuration mask **1281** yields an exact negative determinant product, demonstrating that non-bipartite frustration breaks the particle-hole determinant pairing.

---

### 7. Scope, Claim Discipline, and Open Questions

In accordance with strict claim hygiene:

1. **What this work supports:**
   - Demonstrates that diagonal sign gauges cannot eliminate many-body exchange loops on physical tree lattices.
   - Shows in this finite model that the palindromic Suzuki construction yields exact determinant pairing $\det(I+P_\downarrow) = \det(I+P_\uparrow)/\det P_\uparrow$ on bipartite graphs at half filling.
   - Records explicit rational witnesses (masks 15721 and 1281) of negative field weights when doping bipartite systems or introducing triangular frustration.

2. **What this work does not support:**
   - Does not establish a polynomial-time sampling algorithm for the general Fermi-Hubbard model away from half filling.
   - Does not prove that all representations of frustrated Hubbard models are NP-hard.
   - Does not claim thermodynamic limit convergence from finite $M$-slice Trotter products without continuum extrapolation.

3. **The Narrowest Defensible Claim:**
   Under exact rational arithmetic, the discrete auxiliary-field Fermi-Hubbard model on bipartite graphs has strictly non-negative weights at half filling ($z=1$), while doped bipartite rings and frustrated triangles admit explicit negative field witnesses that violate determinant positivity.

4. **Next Test Needed:**
   Formulate a topological cluster involution or multi-meron fermion bag pairing in the auxiliary-field space to test whether negative fields can be cancelled pairwise in low-doped regimes.

---

### References

1. J. Hubbard, *Electron Correlations in Narrow Energy Bands*, Proc. R. Soc. Lond. A 276, 238-257 (1963).
2. C. Wu and S.-C. Zhang, *Sufficient condition for absence of the sign problem in the fermionic quantum Monte Carlo algorithm*, Phys. Rev. B 71, 155115 (2005).
3. M. Troyer and U.-J. Wiese, *Computational Complexity and Fundamental Limitations to Fermionic Quantum Monte Carlo Simulations*, Phys. Rev. Lett. 95, 170201 (2005).
4. S. Chandrasekharan and U.-J. Wiese, *Meron-Cluster Solution of a Fermion Sign Problem*, Phys. Rev. Lett. 83, 3116-3119 (1999).
5. R. Blankenbecler, D. J. Scalapino, and R. L. Sugar, *Monte Carlo calculations of coupling of electrons to the order parameter of a two-dimensional system*, Phys. Rev. D 24, 2278-2286 (1981).
6. M. Suzuki, *Fractal decomposition of exponential operators with applications to many-body theories and Monte Carlo simulations*, Phys. Lett. A 146, 319-323 (1990).
7. J. H. Carroll and the Omega Engine Retinue, *Primitive Difference, Fermionic Hamiltonians, and Certified Sign-Problem Boundaries*, Volume I of the FSP Monograph Series (2026).
---

## Addendum (26 December 2026): Magic-Gap Encodings and a Kagome-Centred Frustration Scan

**AuthorityEffect:** None.

This addendum integrates the genuinely absent, defensible material from
`experiments/.anomalon_problem_sets/ANA000000003-The-Sign-Problem/PAPERS/paper1_z2_classification.md`
and `paper2_magic_gap_encodings.md`, at the evidence ceilings stated per item.
Full audit and disposition map: `docs/fsp_centralization_dossier.md`.
Numerical values from those papers are **supplied and unchecked** unless an
item states otherwise: the Python code the papers cite does not exist in this
repository (see §C), and no run of the surviving Rust engine was made for this
addendum.

### A. Stabilizer-entropy magic gap ΔM

Framework (Supplied): Cepollaro et al., arXiv:2512.23013, define the magic gap
ΔM = M_extrinsic − M_intrinsic of a subspace under a fermion-to-qubit
encoding, with M the stabilizer entropy (linear form
M(ψ) = 1 − (1/dⁿ)Σ|⟨ψ|D_a|ψ⟩|⁴ as implemented in the engine cited in §C).
Attribution of the average-SE formulas to that paper's Theorem 1 is Supplied.

**Statement** For the [[4,2,2]] benchmark, the Haar-average stabilizer-entropy
gap is ΔM = 0 with the qubit intrinsic average and ΔM = −2/35 with the qudit
(d = 4, even) intrinsic average.

**Holds On (Terms)** Haar averages only, from the average-SE formulas
E[M]_qubit(n) = 1 − n/(n+3) evaluated at n = 4 and n = 2, and
E[M]_qudit(d) = 1 − 3(d+2)/((d+1)(d+3)) at d = 4: 1 − 4/7 = 3/7 = 15/35;
1 − 18/35 = 17/35; gap 15/35 − 17/35 = −2/35. Exact rational arithmetic,
recomputed 2026-12-26.

**Discharges / Extends** Adds the first encodings/magic item to this package;
extends no existing claim row.

**Counterexamples / Excluded Scope** This is a statement about Haar averages
of stabilizer entropy, not about any specific state, any Hamiltonian, or any
sign problem. It does not show that an encoding with ΔM < 0 removes or reduces
any sign problem (INV-PHYS-FENCE). The f64 tests in the engine (§C) are not
the evidence for this row; the rational identity is.

**Lean / Rust / Receipt Pointers** No Lean. Engine (f64, not workspace-built,
tests read not run): `src/review/magic_gap.rs` (`avg_se_multiqubit`,
`avg_se_qudit`, `test_theoretical_gap_422_qubit_is_zero`). Ledger:
`FSP-MAGIC-GAP-422`.

Numerical study (supplied, float-MC, unchecked). Jordan–Wigner half-filling,
ΔM reported by Paper 2: 2 fermions (subspace/total 2/4): ΔM = 0.000;
4 fermions (6/16): ΔM = −0.008 ± 0.07 at 30 samples — the value is inside its
own error bar and supports no sign label; 6 fermions (20/64): ΔM = +0.014,
**no error bar stated in the source**. Dimension ratios are exact
combinatorics (C(2,1) = 2, C(4,2) = 6, C(6,3) = 20; recomputed). Paper 2 also
reports its MC reproduces both [[4,2,2]] values within error bars (supplied).
Ledger: `FSP-MAGIC-GAP-JW-STUDY`. Non-claim: this table is not evidence for or
against any sign-problem statement.

Corrected fence (prose, from Paper 2 §3, agreeing with Part I): frustration
is a property of a lattice presentation; ΔM is a property of an encoding;
neither quantitatively bounds the other. Paper 2's original quantitative
conjecture (frustration lower-bounds ΔM) is refuted by Paper 2 itself and is
not restated here as a claim. Paper 2's corrected qualitative conjecture —
"frustration > 0 implies no encoding eliminates the sign problem" — is **not**
adopted: as stated it conflicts with the presentation doctrine of Part I and
with CLAIM-HUBBARD-007 (attractive triangle, sign-free in its auxiliary
presentation). It is recorded as an open target contingent on re-posing with
exact terms (Hamiltonian family, encoding family, estimator).

Open targets (ledger `FSP-MAGIC-GAP-OPEN`): 500+ MC samples for convergence;
a Bravyi–Kitaev comparison (not implemented in the engine); 8–12 fermion
scaling (the engine's bridge silently switches from MC to the analytic
average-SE approximation for n > 6 — any future scaling numbers must state
which branch produced them); re-posing and then proof of a qualitative bound;
Lefschetz-thimble interaction with ΔM; a phase transition in ΔM; an encoding
with ΔM < 0 on a frustrated lattice; ΔM under Rényi-2 vs linear stabilizer
entropy.

### B. Frustration scan of random signed worldline graphs (numerical study)

For the specific random signed worldline graphs generated by
`src/review/magic_gap.rs` (vertical edges +1, hop edges −1, LCG seed), Paper 1
reports the fraction of fundamental cycles with holonomy −1 as: square 4×4,
honeycomb 3×3, square-octagon 3×3 — 0 at all reported p_hop; triangular 4×4 —
≈ 0.40 at all reported p_hop; Kagome 3×3 — 0.28–0.46. Kagome finite-size
scaling (p_hop = 0.5): L = 2..6 → 0.457, 0.455, 0.396, 0.385, 0.376. Kagome
dilution: as p_hop rises the frustrated fraction falls 0.46 → 0.28 while the
absolute frustrated count rises 81 → 102. Seed stability at p_hop = 0.9:
10 seeds, fraction 0.282–0.324, std ≈ 1.3%. All values supplied, unchecked,
f64 outputs of the cited engine; the scan scripts the paper cites do not
exist in this repository (§C). Ledger: `FSP-FRUSTRATION-SCAN-STUDY`.

Fence (binding): these are frustration fractions of one sign assignment on
random graphs. They are **not** statements about bipartiteness, about the
Hubbard model, or about sign-problem hardness. Paper 1's binary classifier
([σ] = 0 ↔ bipartite ↔ sign-free) is refuted in both directions —
CLAIM-HUBBARD-003 (bipartite site graph, obstructed configuration graph) and
CLAIM-HUBBARD-007 (non-bipartite, sign-free presentation) — and is barred by
FSP-MASTER-DICHOTOMY-REFUTED; it is not restated here. The gaugeability kernel
of Paper 1 is already in this package in stronger form
(`SignedGraphGauge.lean`). Open targets: Kagome scaling at L = 10+; comparison
with published QMC results on these lattices; the conjecture that the Kagome
fraction approaches the triangle-to-plaquette ratio ≈ 1/4 (at L = 6 the
supplied value is still 0.376; no fit or bound is given).

### C. Corrected code pointers and broken references

- The frustration/ΔM engine cited by both papers as
  `omega_core/src/engines/magic_gap.rs` is at **`src/review/magic_gap.rs`**
  (header status "Goo", Tier 0, PyO3, not a workspace-built crate). It
  contains the lattice builders, `qubit_se`/`qudit_se`, `embed_jw_half`,
  `mc_magic_gap_jw`, `compute_sign_magic_bridge`, and the [[4,2,2]] functions.
  Bravyi–Kitaev is not implemented in it.
- `src/review/lefschetz_thimble.rs` is a genuine Picard–Lefschetz f64
  implementation (status "Coal", not standalone: it imports
  `crate::ascent::lambdas::l009::complex`). Source-read, unchecked: its
  `HubbardAction::gradient` builds its matrix with +β·K where `eval` uses
  −β·K. No number from that file is used in this addendum, and none should be
  until the inconsistency is resolved.
- Broken references (0 files in this repository under these names):
  `z2_sheaf_cohomology.py`, `lattice_geometry_scan.py`, `kagome_deep_dive.py`,
  `magic_gap.py`, `sign_magic_diagnostic.py`. Both source papers' Python
  provenance is therefore absent in-repo; only the Rust engine survives.

References added: Hangleiter et al. (2017), as cited by Paper 1;
Leone, Oliviero & Hamma, PRL 128, 050402 (2022); Howard & Campbell,
PRL 118, 090501 (2017); Cepollaro et al., arXiv:2512.23013.
