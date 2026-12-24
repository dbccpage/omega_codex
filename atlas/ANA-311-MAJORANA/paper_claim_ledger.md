# The Majorana problem — claim ledger

Consolidated edition, 10 December 2026 · [Paper](paper.md) · [Edition history](paper_change_log.md)

The original IDs retain their meanings. A row can contain a model definition, a prose proof, a finite computation, and an open device question with different evidence for each. “Lean” below refers to the proposition in the linked local file. “Recorded” identifies a result deposited by an earlier edition. All receipts have `AuthorityEffect: None›.

## Monograph and QM-212 crosswalk

| Original IDs | Result and terms in this edition | Evidence and limit |
|---|---|---|
| MAJ-C1 · QM_212-C1 | Identifying a target from measured data requires the target to be constant on each measurement fiber. The device realization remains open. | §1 and §7. `kernel_blocks_linear_decoder› and `augmented_probe_separates› apply to declared maps. [Lean](lean4/ExactWitnesses.lean) |
| MAJ-C2 · QM_212-C2 | If $D_1D_0=0$, image, closed non-image, and open residuals partition $C^1$. | §2 proves exhaustion by cases. `trichotomy_pairwise_disjoint› proves exclusion on the given complex. [Lean](lean4/Core.lean) |
| MAJ-C3 · QM_212-C3 | Dense elimination decides the three-way split in $O(n^3)$ field operations, where $n$ bounds all three dimensions. | Algorithm and prose bound. `gaussian_elimination_cubic_bound› proves $n^3\le n^3$ for a defined cost. End-to-end complexity in Lean remains open. [Implementation](code/python/omega_engine_majorana/engines/terminalizer.py) |
| MAJ-C4 · QM_212-C4 | A failed boundary composition or malformed carrier receives `RepresentationInvalid›. | `nilpotency_refusal_sound› gives the formal implication from a counterexample vector. The executable checks shape and composition. [Regression inventory](code/python/omega_engine_majorana/tests/test_representation_invalid_inventory.py) |
| MAJ-C5 · QM_212-C5 | Planar and periodic schedules are finite cell models. Threshold and hardware conclusions require a noise model and an architecture. | The Lean implication from `err_weight < code_distance› to itself supplies no threshold estimate. [Paper §3](paper.md#3-recovery-from-a-syndrome) |
| MAJ-C6 · QM_212-C6 | The wire Hamiltonian and its phase diagram are imported. Sweet-spot bulk pairs leave the boundary modes unpaired in the model. | Finite index and decoupling facts. The all-length two-twist result has its own terms in M-R1. [GIN and Kitaev](lean4/GinAndKitaev.lean) |
| MAJ-C7 · QM_212-C7 | With the stated Ising data, $F^2=I$, $B_1B_2B_1=B_2B_1B_2$, and all four specialized hexagon entries agree. | Exact cyclotomic arithmetic, with cleared denominators in Lean. The older floating comparison and its correction are dated below. [Lean](lean4/ExactWitnesses.lean) · [Python](code/python/omega_engine_majorana/engines/exact_algebraic_verifier.py) |
| MAJ-C8 · QM_212-C8 | Parity eigenvalues and sector bookkeeping are algebraic observables. A capacitance measurement requires a separate forward and readout model. | Declared CAR/parity structure and finite-sector controls. [Clifford parity](lean4/MajoranaCliffordParity.lean) |
| MAJ-C9 · QM_212-C9 | Sign cancellation or Pfaffian positivity holds for specified symmetries and pairings. General sign sampling remains open here. | Involution argument and signed pushforward counterexample. [GIN](lean4/FermionGinCore.lean) · [Pushforward](lean4/ContainerlessSignPushforward.lean) |
| MAJ-C10 · QM_212-C10 | A vendor narrative supplies neither a carrier identification nor an error-qualified detector map. | Experimental inference remains open. [Readout boundary](code/python/omega_engine_majorana/engines/finite_readout.py) |
| MAJ-C11 · QM_212-C11 | A zero face syndrome can contain a nontrivial logical class. | `local_green_not_global_red› unpacks a definition. The eight-edge obstruction and class counts have a separate proof. [Readout obstructions](lean4/MajoranaReadoutObstructions.lean) |
| MAJ-C12 · QM_212-C12 | The disk, cylinder and torus fixtures give first cohomology dimensions 0, 1 and 2 from matrix ranks. | Python computes the ranks. Lean's topology-tag equalities evaluate assigned integers, and the Mathlib companion checks arithmetic on supplied ranks. [Carrier tests](code/python/omega_engine_majorana/tests/test_surface_carrier.py) · [Companion](lean4/EvaluatorControls.lean) |
| MAJ-C13 · QM_212-C13 | The former tetron construction fills its independent cycles at $T=1,\dots,4$, leaving no logical class. | Retraction of a carrier interpretation. An identity-map model in Lean illustrates the obstruction. [Legacy carrier](code/python/omega_engine_majorana/carriers/tetron_carrier.py) · [Controls](lean4/ReadoutControls.lean) |
| MAJ-C14 · QM_212-C14 | The $3\times4$ torus fixture gives class weights $0,3,4,7$. Grid-family formulas describe the computed fixtures. | The $2\times2$ minimum is proved by enumeration in Lean. The all-grid distance formula remains a separate obligation. [Finite proof](lean4/TorusDistance.lean) · [Report](code/python/omega_engine_majorana/artifacts/tetron_homology_report.json) |
| MAJ-C15 · QM_212-C15 | Arbitrary binary minimum coset weight is NP-hard. A visited candidate gives an upper bound. A feasible cut dual gives a lower bound. Equality after rounding certifies the weight. | Complexity is imported for the general code family. The search and LP witnesses are checked on supplied instances. [Lean weak duality](lean4/ExactWitnesses.lean) · [Python](code/python/omega_engine_majorana/engines/harmonic.py) |
| MAJ-C16 · QM_212-C16 | The historical $6\times6$ run reported about 17 ms per residual for the three-way split. | Historical machine timing. It supplies neither a worst-case wall-clock guarantee nor the cost of computing a minimum. [Deposited benchmark](code/python/omega_engine_majorana/artifacts/tetron_homology_report.json) |
| MAJ-C17 · QM_212-C17 | On the binary alphabet and finite $p\ge1$, the sum of the $p$th powers equals Hamming weight. The minimizers coincide. | Coordinatewise prose proof. The Core statement repeats the weight fold. The Mathlib companion checks each binary coordinate for positive integral exponent. [Core](lean4/Core.lean) · [Companion](lean4/EvaluatorControls.lean) |
| MAJ-C18 | Minimizing the positive model envelope compares leakage with poisoning. Inferring a lower bound on measured defect remains open. | `transfer_defect_lower_bound_pos› proves a product of positive naturals is positive. `defect_zero_below_envelope› supplies the zero-defect control. [Controls](lean4/ReadoutControls.lean) |
| MAJ-C19 | For the stipulated terms $a/T^2+bT^p$ the minimized power of $b$ is $2/(p+2)$. A bath-to-exponent and device-error derivation remains open. | Conditional calculation and numerical model. [Python transfer models](code/majorana_transfer_bounds.py) |
| MAJ-C20 | A model with $M$ arms has $\binom M2$ unordered pairs. Disorder and transfer estimates depend on the specified gap and couplings. | `multiterminal_crosstalk_channels_pos› proves positive channel count for $M\ge4$. Physical disorder law and error floor remain open. [Core](lean4/Core.lean) · [Model tests](code/tests/unit/test_open_system_transfer_bounds.py) |

## Terminalization preprint

| ID | Original subject | Current disposition |
|---|---|---|
| CLM-MJ-001 | Polynomial finite terminalization | §2 gives the elimination algorithm and its field-operation bound. Minimum-weight repair has separate complexity. |
| CLM-MJ-002 | Residual trichotomy | MAJ-C2. Exactness and closedness refer to the supplied maps. |
| CLM-MJ-003 | 30 unit tests in 0.126 seconds | Historical measurement from the July preprint. This edition's runs are recorded in the change log. |
| CLM-MJ-004 | Three-channel example | §2 gives each residual and its witness. M-R5 identifies the runnable demonstration. |
| CLM-MJ-005 | Proposed nilpotency, trichotomy and runtime formalization | Pairwise exclusion and the refusal implication now have proofs. The preprint's proposed full algorithm, complexity and refinement theorem remains open. |
| CLM-MJ-006 | Device and authority boundary | §1 and §7 state the missing physical terms. A recomputed certificate is a finite algebraic receipt. |

## Readout program

| ID | Source status | Result in the unified paper |
|---|---|---|
| M-R1 | recorded | For every $L=m+2$, the two fixed points have equal squared matrices and Pfaffian products $+1,-1$. The local integer census covers $L=2,\ldots,12$. [Proof](lean4/MajoranaReadoutObstructions.lean) |
| M-R2 | recorded | All 32 closed records have zero syndrome. Eight coboundaries partition them into four loop classes. Two binary readings are minimal for naming the four classes. [Proof](lean4/MajoranaReadoutObstructions.lean) |
| M-R3 | checked | Minimum nontrivial weight two, no closed single edge, guaranteed correction radius zero, on the specified eight edges. [Proof](lean4/TorusDistance.lean) |
| M-R4 | killed | The proposed unweighted binary $\ell^1$ versus $\ell^2$ minimizer separation is refuted. [Paper §4](paper.md#4-tetron-arrays-and-the-cost-of-a-representative) |
| M-R5 | reported | The three-channel engine emits the exact, closed and open witnesses in §2. These fixture outputs are independently replayed. [Replay](code/python/readout_replay.py) |
| M-R6 | open | Device Hamiltonian and bath, resolved twist and loop measurements, carrier identification, and a justified bridge to the measured apparatus remain outstanding. [Refusal code](code/python/omega_engine_majorana/engines/finite_readout.py) |

## Tetron benchmark and falsifiers

IDs in this table belong to the 5 August tetron ledger. “Measured” refers to the recorded instances. The artifact retains the exact inputs and outputs of its ten certificate rows. [Report](code/python/omega_engine_majorana/artifacts/tetron_homology_report.json)

| ID | Result, cost or unresolved comparison |
|---|---|
| A1 | The constructed surfaces satisfy $D_1D_0=0$ on the tested sizes. |
| A2 | Computed Betti numbers match the rank and Euler-characteristic calculations. |
| A3 | The former tetron carrier has trivial first cohomology on sizes 1–4. |
| A4 | Exhaustive image search agrees with an independent enumeration over all vertex assignments on the small fixtures. |
| A5 | Exact minimum and canonical bit-mask tie break are constant over the coset. |
| A6 | The returned gauge $\alpha$ reconstructs the exhibited representative. |
| A7 | Closed-class coordinates are additive and gauge invariant. Open residuals have no $H^1$ coordinates. |
| A8 | Disk, cylinder and torus fixture distances have the values described in MAJ-C14. |
| A9 | The $3\times4$ diagonal class has weight $3+4=7$. |
| A10 | Each closed class contains $2^{\operatorname{rank} D_0}$ records. The small-carrier census checks this independently. |
| A11 | The search-budget flag controls whether the classifier emits `TypedHarmonic›. |
| A12 | Classified receipts replay from matrices, residual and budget. Tampering with a derived certificate field fails verification. |
| A13 | One historical uniform sample gave 400/400 open records. The exact uniform probability of closedness is $2^{-\operatorname{rank}D_1}$. |
| B1 | The RREF representative attained the minimum on the reported closed cosets of four small fixtures. Generalization is open. |
| B2 | On the sampled open cosets, RREF exceeded the minimum in 36–54%, with largest observed gap four. |
| B3 | Equivalence to a private-Majorana construction with explicit coupler plaquettes remains unverified. |
| C1 | Three-way classification uses elimination. The $6\times6$ timing is historical. |
| C2 | Exact Gray-code traversal costs $2^{\operatorname{rank}D_0}$ visits. On graph incidence matrices the objective counts unsatisfied signed edge constraints. |
| C3 | The $6\times6$ torus image has $2^{35}$ elements. The historical dense-Hilbert baseline estimated 1,024 GiB at that size and did not run it. |
| D1 | Binary $\ell^p$ minimizers coincide. A real-valued Hodge comparison uses another carrier. |
| D2 | A tetron 2-cell is a model input. Physical Majorana operation requires experimental evidence. |
| D3 | A dense eigensolve and a parity-class computation have different outputs. Their timings cannot establish a capability comparison. |
| D4 | `AuthorityEffect: None›. The diagnostic terminal carries its algebraic witness. |
| D5 | Minimizing within one gauge coset on an open residual does not decode the full syndrome fiber. |
| E | The dated record leaves higher-genus extrapolation, private modes, stronger search methods, Rust benchmarking and live cross-language parity open for that implementation. |
| F1 | Historical Rust structure tables agreed with static Python fixtures on seven instances. |
| F2 | Historical Rust and Python four-class weight tables agreed on the $3\times4$ fixture. |
| F3 | The recorded Rust projection agreed with brute force on its tested domain. |
| F4 | The recorded Rust classifier also downgraded capped searches. |
| F5 | The originating Rust suite recorded 79 tests and eight killed mutations. This entry preserves that run's provenance. |

The proposed discrimination tiers ask whether an exhibited dual closes a cost gap, whether a specified detector distinguishes alternative states, and which operations lie in a proposed simulation class. An LP gap, equal readings on differently labeled states, and an operation outside the class are the respective falsifiers. [Paper §7](paper.md#7-transfer-to-a-device-remains-open)

## Fermionic covariance checks (14 December 2026)

These rows are independent calculations of definitions stated by Erickson Tjoa, *FermionicLean* (Apache-2.0, <https://github.com/etjoa002/FermionicLean>). He is not a coauthor and did not approve the manuscript. The shared citation for the origin column is: Bravyi, *Lagrangian representation for fermionic linear optics*, Quantum Information and Computation 5, 216 (2005), arXiv:quant-ph/0404180; Bravyi and Kitaev, *Fermionic quantum computation*, Annals of Physics 298, 210 (2002), doi:10.1006/aphy.2002.6254, arXiv:quant-ph/0003137; Kraus, Schuch, Verstraete and Cirac, *Fermionic projected entangled pair states*, Physical Review A 81, 052338 (2010), doi:10.1103/PhysRevA.81.052338, arXiv:0904.4667. Lecture-note sections, now condensed in `docs/01_covariance_matrices.md` (Majorana covariance admissibility; contraction against a bond; Bravyi Sec. 4 and Kraus et al. Sec. II) and `docs/02_fock_gaussian_states.md` (the CAR). Vendored digest `d6df4f6d9eefac8b3d7369663a42ba4ca43e55de828ae423b1cb5c2307460028`, worktree commit `ba02f5a7a48d99c904b3660ec7cfce6c3c743122`, Lean toolchain pin `leanprover/lean4:v4.35.0-rc3`, Mathlib revision `c55e6e786f49471c72fbddbec5415808896aec1e`. `MajoranaPaper` imports none. The upstream library is copied at `lean4/FermionicLean`.

| Claim ID | Mathematical statement | Origin and attribution | Assumptions | Lean declaration | Python check | Status | Limitations |
| --- | --- | --- | --- | --- | --- | --- | --- |
| FL-COV-01 | One-mode, two-mode, and three-mode Jordan–Wigner lists satisfy \(\{c_a,c_b\}=2\delta_{ab}I\). The two-mode operators are \(X\otimes I\), \(Y\otimes I\), \(Z\otimes X\), \(Z\otimes Y\). Block order is the even/odd split. The list \((X,X)\) does not satisfy the relation. | Shared citation above. `CONVENTIONS.md`, reconstructed here. | \(n\in\{1,2,3\}\). | `FermionicCovarianceCore.one_mode_car_holds`, `two_mode_car_holds`, `two_mode_block_car_holds`, `three_mode_car_holds`, `duplicate_x_pair_fails`; source added, review replay pending | `test_one_and_two_mode_car_and_a_pair_that_fails` | `EXACT_FINITE_CHECK` | \(n=4\) raises `fock_dimension_ceiling_n_3`. An unknown order string raises `ValueError`. Not his all-\(n\) theorem. |
| FL-COV-02 | The vacuum projector has covariance \(-\Omega_1\). | Shared citation above, computed from the trace formula. | One mode, block order equals interleaved order. | `FermionicCovarianceCore.vacuum_covariance_is_minus_omega_cleared`; source added, review replay pending | `test_vacuum_covariance_is_minus_omega_and_two_states_share_a_different_one` | `EXACT_FINITE_CHECK` | Not a proof that every pure covariance is \(-\Omega\). |
| FL-COV-03 | \(\lvert+\rangle\langle+\rvert\) and \(I/2\) have covariance \(0\) and are different matrices. | Shared citation above. The pure-covariance uniqueness sentence is Tjoa's README, not this pair. | One mode. \(\Gamma=0\) does not satisfy \(\Gamma^2=-I\). | `FermionicCovarianceCore.plus_and_mixed_covariances_collide_cleared` (common scalar 2); source added, review replay pending | same test | `COUNTERMODEL` | Unrestricted density matrices: the plus projector does not commute with fermion parity. Does not refute uniqueness on a pure covariance. |
| FL-COV-04 | Antisymmetric-entry counts and Hermitian trace-one counts are \((0,0)\), \((1,3)\), \((6,15)\) at \(n=0,1,2\). The count gap is not a non-injectivity proof. | Shared citation above. Size count. Cardinality blocks the inference. | \(n\ge 0\). | None | `test_parameter_counts_are_not_a_noninjectivity_proof` | `EXACT_FINITE_CHECK` | The refusal carries the counts in its reason. FL-COV-03 is the counterexample. |
| FL-COV-05 | For \(A=0\), \(B=I\), \(C=-I\), \(D=0\), contraction against \(\Omega\) equals \(-\Omega\). Contraction against \(I\) is not antisymmetric. With \(B=\operatorname{diag}(1,2)\), \(C=I\), and \(D=\begin{pmatrix}1&0\\0&0\end{pmatrix}\), contraction against \(\Omega_1\) equals \(\begin{pmatrix}0&1\\-2&-2\end{pmatrix}\). Singular \(I-D\beta\) raises from the inversion. | Shared citation above. `def:contract`. | Those blocks. Invertibility is a hypothesis. | None | `test_contraction_closed_form_singular_case_and_failed_antisymmetry` | `EXACT_FINITE_CHECK` | Antisymmetry is not guaranteed without compatible block hypotheses and a suitable \(\beta\). |
| FL-COV-06 | On \(\Phi^+\), the partial trace is \(I/2\). Contraction against \(0\) equals that partial-trace covariance, and contraction against \(\Omega\) equals \(\Omega_1\). | Shared citation above. Computed from the trace formula and contraction. | Two modes, interleaved order, last qubit fastest. | None | `test_contraction_against_zero_matches_partial_trace_and_omega_does_not` | `COUNTERMODEL` | Neither partner is Tjoa's bond \(\beta\). One numerical match is not identification of the two operations. |
| FL-COV-07 | Block-order \(\Omega_2\), permuted by \((0,2,1,3)\), equals \(\Omega_1\oplus\Omega_1\). | Shared citation above. Block-versus-interleaved convention. | \(n=2\). | `FermionicCovarianceCore.block_omega_and_interleaved_direct_sum_agree`; source added, review replay pending | `test_block_omega_and_interleaved_direct_sum_agree` | `EXACT_FINITE_CHECK` | Not a general Fourier convention. |
| FL-COV-08 | \(\Omega_1\) and \(0\) are admissible \(2\times 2\) matrices; \(2\Omega_1\) is antisymmetric and not admissible. Both diagonal entries enter the principal-minor test, so \(\begin{pmatrix}0&0\\0&-1\end{pmatrix}\) is not positive semidefinite. A matrix that is not \(2\times 2\), including \(0\oplus 3\Omega_1\) and a \(3\times 3\) zero matrix, is refused. | Shared citation above. `sec:majorana`. Principal minors of a \(2\times 2\) matrix. | Exactly \(2\times 2\). | `FermionicCovarianceCore.omega1_is_admissible_and_squares`, `zero_is_admissible_but_not_pure`, `scaled_omega_not_admissible`, `negative_tail_is_not_psd`, `direct_sum_outside_the_2x2_test`, `zero3_outside_the_2x2_test`; source added, review replay pending | `test_two_by_two_admissibility_is_not_a_larger_psd_test` | `EXACT_FINITE_CHECK` | Not \(\lVert\Gamma v\rVert\le\lVert v\rVert\) for every \(v\), and not \(I+i\Gamma\succeq 0\) in general. The refusal reason is `psd_check_only_for_2x2`. |
| FL-COV-09 | Two distinct parity-invariant diagonal density matrices, with weights on 00/11 and 01/10 respectively, both have zero covariance. | Independent trace calculation. | Two modes, different parity sectors. | None | `test_parity_invariant_two_mode_covariance_collision` | `COUNTERMODEL` | Regression added; not independently replayed. Not a claim within one fixed parity sector. |
| FL-CHK-BOND | Tjoa's `checks/bond_state_and_three_site.py` prints the bond-state covariance and several three-site contractions, and exits 0. | Erickson Tjoa, `_ow/FermionicLean-main/checks/bond_state_and_three_site.py`, run from `_ow/FermionicLean-main`. | His script and `checks/three-site-data.json`. | None imported | That script, exit 0 | `NUMERICAL_CHECK` | Floating point and `np.allclose`. This row does not state \((304/125)^2\). |
| FL-CHK-THREE | Tjoa's `checks/three_site_exact.py` passes its assertions in exact rational arithmetic. It prints \(\det(1-D\beta_3)=92416/15625=(304/125)^2\). | Erickson Tjoa, `_ow/FermionicLean-main/checks/three_site_exact.py`, run from `_ow/FermionicLean-main`. | His script and `checks/three-site-data.json`. | None imported. Distinct from `Sealed.three_site`. | That script, exit 0 | `EXACT_FINITE_CHECK` | The printed determinant is this script's output. It is not the sealed Lean declaration. |
| FL-CHK-KITAEV | Tjoa's `checks/kitaev_block_modes.py` passes its assertions in exact rational arithmetic for the block-mode counts in `rem:kitaev-block`. | Erickson Tjoa, `_ow/FermionicLean-main/checks/kitaev_block_modes.py`. The remark `rem:kitaev-block`, after the cut entanglement-rank bound, is condensed in `docs/02_fock_gaussian_states.md`. | His script. | None. The remark says the computation is not formalized. | That script, exit 0 | `EXACT_FINITE_CHECK` | Not `Sealed.kitaev_gap` and not a device claim. |
| FL-CHK-NORM | Tjoa's `checks/normalization_overlap.py` passes all 138 pairs and the degenerate cases inside the stated tolerances. | Erickson Tjoa, `_ow/FermionicLean-main/checks/normalization_overlap.py`. The remark `rem:overlap` is condensed in `docs/02_fock_gaussian_states.md`. | His script, \(n+m\le 4\). | None. The remark says the closed form is not proved. | That script, exit 0 | `NUMERICAL_CHECK` | Absolute tolerance `1e-12`. Not a Lean proof of \(2^{-m}\sqrt{\det(1-D\beta)}\). |
| FL-SEALED-01 | `verify/comparator.json` lists 79 names, `Sealed.admissible_def` through `Sealed.kitaev_gap`, including `Sealed.three_site`, `Sealed.gaussian_iff` (Wick's rule in `verify/CORE.md`), `Sealed.kitaev_ground_state`, `Sealed.pure_gap`, and `Sealed.kitaev_gap`. | Erickson Tjoa, `_ow/FermionicLean-main/verify/comparator.json` and `verify/CORE.md`. | The sealed list as read. | None imported into `MajoranaPaper`. The library sources are at `lean4/FermionicLean`. The sealed files were read from `_ow/FermionicLean-main/verify` and removed with that snapshot. | List counted. `lake comparator --config verify/comparator.json --paranoid` exited 2. | `UPSTREAM_FORMALIZED` | The comparator did not start: `bwrap` needs Linux namespaces. Not `REPLAYED_UPSTREAM`. Not compared with §5. The copied library was not rebuilt. |
| FL-NOTE-01 | `rem:overlap` states the closed form \(2^{-m}\sqrt{\det(1-D\beta)}\) as expected and not proved. `rem:kitaev-block` says its block-mode computation is not formalized, and that sufficiency of the stated condition is observed numerically and not proved. | Erickson Tjoa. The remarks are condensed in `docs/02_fock_gaussian_states.md`. | The remarks as written. | None. They are not in the 79-name list. | The script rows are separate. | `CONJECTURE` | Not a paper proof. The numerical overlap check is FL-CHK-NORM. The exact block-mode check is FL-CHK-KITAEV. Not a device target. |

## Research register

| Nodes | Role |
|---|---|
| MAJ-01 · MAJ-02 · MAJ-03 | Cochain split, CAR/Jordan–Wigner, involution cancellation and sweet-spot boundary modes. |
| MAJ-04 · MAJ-05 · MAJ-06 | Ring twist product, torus detector inadequacy, finite distance and repair radius. |
| MAJ-07 · MAJ-08 · MAJ-09 | Binary norm identity and carrier retraction, exact Ising data, minimum coset weight and LP dual bounds. |
| MAJ-10 · MAJ-11 | Conditional noise/disorder schedules and the imported continuum complexity boundary. |
| MAJ-12 · MAJ-13 · MAJ-14 | Device and readout terms, then an engineering viability assessment. All three remain open. |

The deposited [research DAG](majorana_research_dag.json) records dependencies. The following crosswalk preserves the October audit so that later finite results can be compared with what was open at the time. TFQ-1171 now has exact specialized algebra, TFQ-1181 has the finite weak-duality certificate, and TFQ-1182 has finite measurement counterexamples. The lower bounds and device obligations retain the scopes above.

## Historical DAG reconciliation

The audit of 21 October recorded 46 new records and three aliases, with 29 unchanged dispositions, 13 lowered, one raised, and three reclassified among the new records. The source and audited columns below are the recorded labels for that date. The YAML register was removed on 2026-12-11. The table below is the remaining copy of that 21 October audit. The three errata from that register are at the end of this file.

| Source id | Kind | TFQ record | DAG node | Source claimed | Audited | Reconciliation |
|---|---|---|---|---|---|---|
| `MAJ-C1` | NEW | TFQ-1162 | `MAJ-REALIZATION-PACKET-GAP` | DEFINITION | **DEFINITION** | same |
| `MAJ-C2` | NEW | TFQ-1141 | `MAJ-TRICHOTOMY-PAIRWISE-EXCLUSION` | PROVED_LEAN | **PROVED_LEAN** | same |
| `MAJ-C3` | NEW | TFQ-1143 | `MAJ-TRICHOTOMY-ELIMINATION-DECISION` | COMPUTATIONALLY_CHECKED | **PROVED_PROSE** | raised |
| `MAJ-C4` | NEW | TFQ-1144 | `MAJ-NILPOTENCY-REFUSAL` | PROVED_LEAN | **DEFINITION** | reclassified |
| `MAJ-C5` | NEW | TFQ-1150 | `MAJ-SURFACE-SHADOW-FENCE` | DEFINITION | **DEFINITION** | same |
| `MAJ-C6` | NEW | TFQ-1167 | `MAJ-IMPORT-KITAEV-CHAIN` | DEFINITION | **IMPORTED_ASSUMPTION** | reclassified |
| `MAJ-C7` | NEW | TFQ-1170 | `MAJ-IMPORT-ISING-ANYONS` | DEFINITION | **IMPORTED_ASSUMPTION** | reclassified |
| `MAJ-C8` | NEW | TFQ-1173 | `MAJ-PARITY-OBSERVABLE-FENCE` | DEFINITION | **DEFINITION** | same |
| `MAJ-C9` | ALIAS | TFQ-0409 | `FSP-EFFICIENT-SAMPLING-OBLIGATIONS` | FENCED | **OPEN** | restated in trunk |
| `MAJ-C10` | NEW | TFQ-1165 | `MAJ-HARDWARE-NARRATIVE-QUARANTINE` | DEFINITION | **DEFINITION** | same |
| `MAJ-C11` | NEW | TFQ-1146 | `MAJ-LGGR-TORUS-INSTANCE` | PROVED_LEAN | **COMPUTATIONALLY_CHECKED** | lowered |
| `MAJ-C12` | ALIAS | TFQ-0184 | `TFQ-0184` | VERIFIED | **OPEN** | restated in trunk |
| `MAJ-C13` | NEW | TFQ-1154 | `MAJ-LEGACY-CARRIER-RETRACTION` | PROVED_LEAN | **CONDITIONAL** | lowered |
| `MAJ-C14` | NEW | TFQ-1155 | `MAJ-TORUS-3X4-COSET-WEIGHTS` | COMPUTATIONALLY_CHECKED | **COMPUTATIONALLY_CHECKED** | same |
| `MAJ-C15` | NEW | TFQ-1158 | `MAJ-PHI1-SYNDROME-DECODING` | PROVED_LEAN | **CONDITIONAL** | lowered |
| `MAJ-C16` | NEW | TFQ-1160 | `MAJ-TORUS-6X6-BENCHMARK` | COMPUTATIONALLY_CHECKED | **COMPUTATIONALLY_CHECKED** | same |
| `MAJ-C17` | NEW | TFQ-1161 | `MAJ-LP-INVARIANCE-BINARY` | PROVED_LEAN | **PROVED_PROSE** | lowered |
| `MAJ-C18` | NEW | TFQ-1177 | `MAJ-OPEN-LINDBLAD-TRANSFER-ENVELOPE` | PROVED_LEAN | **OPEN** | lowered |
| `MAJ-C19` | NEW | TFQ-1178 | `MAJ-OPEN-NON-MARKOVIAN-ENVELOPE` | PROVED_LEAN | **OPEN** | lowered |
| `MAJ-C20` | NEW | TFQ-1179 | `MAJ-OPEN-MULTITERMINAL-ENVELOPE` | PROVED_LEAN | **OPEN** | lowered |
| `MAJ-CLAIM-DISTANCE-FAMILY` | NEW | TFQ-1156 | `MAJ-OPEN-DISTANCE-FAMILY` | PROVED_PROSE | **OPEN** | lowered |
| `MAJ-COMP-BUDGET-CAP` | NEW | TFQ-1159 | `MAJ-CAPPED-COSET-SEARCH` | COMPUTATIONALLY_CHECKED | **COMPUTATIONALLY_CHECKED** | same |
| `MAJ-COMP-SYNDROME-READOUT` | NEW | TFQ-1164 | `MAJ-SYNDROME-READOUT-INADEQUATE` | COMPUTATIONALLY_CHECKED | **COMPUTATIONALLY_CHECKED** | same |
| `MAJ-COMP-TETRON-BETTI` | NEW | TFQ-1152 | `MAJ-TETRON-BETTI-COMPUTED` | COMPUTATIONALLY_CHECKED | **COMPUTATIONALLY_CHECKED** | same |
| `MAJ-COR-DISTANCE-WEIGHT` | NEW | TFQ-1148 | `MAJ-DISTANCE-WEIGHT-CORRECTION` | PROVED_PROSE | **OPEN** | lowered |
| `MAJ-DEF-DETECTOR-INADEQUATE` | NEW | TFQ-1163 | `MAJ-DETECTOR-INADEQUATE` | DEFINITION | **DEFINITION** | same |
| `MAJ-DEF-PARITY-SCHEDULE` | NEW | TFQ-1138 | `MAJ-F2-PARITY-SCHEDULE` | DEFINITION | **DEFINITION** | same |
| `MAJ-DEF-PHI1-F2` | NEW | TFQ-1140 | `MAJ-PHI1-HAMMING-COSET` | DEFINITION | **DEFINITION** | same |
| `MAJ-DEF-TETRON-CARRIER` | NEW | TFQ-1151 | `MAJ-TETRON-ARRAY-CARRIER` | DEFINITION | **DEFINITION** | same |
| `MAJ-DEF-TRICHOTOMY-LABELS` | NEW | TFQ-1139 | `MAJ-TRICHOTOMY-LABELS` | DEFINITION | **DEFINITION** | same |
| `MAJ-EX-TORUS-2X2` | NEW | TFQ-1145 | `MAJ-TORUS-2X2-WORKED-GRID` | PROVED_PROSE | **COMPUTATIONALLY_CHECKED** | lowered |
| `MAJ-FENCE-DIAGNOSTIC-LABELS` | ALIAS | - | `DS-QM212-MAJORANA-PROBLEM` | - | **PROVED_LEAN** | restated in trunk |
| `MAJ-FENCE-NONCLAIMS` | NEW | TFQ-1166 | `MAJ-BINDING-NONCLAIMS` | DEFINITION | **DEFINITION** | same |
| `MAJ-GIN-INVOLUTION-CANCEL` | NEW | TFQ-1175 | `MAJ-GIN-INVOLUTION-PAIR-CANCEL` | PROVED_LEAN | **PROVED_LEAN** | same |
| `MAJ-GIN-ROUTING` | NEW | TFQ-1176 | `MAJ-GIN-TERMINAL-ROUTING` | DEFINITION | **DEFINITION** | same |
| `MAJ-IMPORT-BMVT` | NEW | TFQ-1157 | `MAJ-IMPORT-COSET-WEIGHT-NP-HARD` | IMPORTED_ASSUMPTION | **IMPORTED_ASSUMPTION** | same |
| `MAJ-ISING-BRAID-CHECK` | NEW | TFQ-1171 | `MAJ-ISING-BRAID-EXACT-OPEN` | COMPUTATIONALLY_CHECKED | **OPEN** | lowered |
| `MAJ-KITAEV-EDGE-INDEX` | NEW | TFQ-1168 | `MAJ-KITAEV-EDGE-INDEX-DISJOINT` | PROVED_LEAN | **PROVED_LEAN** | same |
| `MAJ-KITAEV-SWEETSPOT-EXACT` | NEW | TFQ-1169 | `MAJ-KITAEV-SWEETSPOT-EXACT` | PROVED_LEAN | **COMPUTATIONALLY_CHECKED** | lowered |
| `MAJ-LEAN-ENVELOPE-NAT` | NEW | TFQ-1180 | `MAJ-ENVELOPE-NAT-ARITHMETIC` | PROVED_LEAN | **PROVED_LEAN** | same |
| `MAJ-LEMMA-TRIVIAL-H1` | NEW | TFQ-1153 | `MAJ-TRIVIAL-H1-NO-CLOSED` | PROVED_LEAN | **PROVED_LEAN** | same |
| `MAJ-MAJORANA-BRAID-YB` | NEW | TFQ-1172 | `MAJ-MAJORANA-BRAID-YB-EXACT` | COMPUTATIONALLY_CHECKED | **COMPUTATIONALLY_CHECKED** | same |
| `MAJ-OPEN-EVIDENCE-ADEQUACY` | NEW | TFQ-1182 | `MAJ-OPEN-EVIDENCE-ADEQUACY` | OPEN | **OPEN** | same |
| `MAJ-OPEN-LOCALITY-VIABILITY` | NEW | TFQ-1149 | `MAJ-OPEN-LIEB-ROBINSON-LOCALITY` | OPEN | **OPEN** | same |
| `MAJ-OPEN-LP-DUAL-CEILING` | NEW | TFQ-1181 | `MAJ-OPEN-LP-DUAL-CERTIFIED-CEILING` | OPEN | **OPEN** | same |
| `MAJ-OPEN-POISSON-SCHRODINGER` | NEW | TFQ-1183 | `MAJ-OPEN-POISSON-SCHRODINGER` | OPEN | **OPEN** | same |
| `MAJ-PARITY-SECTOR-EXACT` | NEW | TFQ-1174 | `MAJ-PARITY-SECTOR-SPLIT-EXACT` | COMPUTATIONALLY_CHECKED | **COMPUTATIONALLY_CHECKED** | same |
| `MAJ-THM-SYNDROME-RECOVERY` | NEW | TFQ-1147 | `MAJ-SYNDROME-RECOVERY-CRITERION` | PROVED_PROSE | **PROVED_PROSE** | same |
| `MAJ-THM-TRICHOTOMY-EXHAUSTIVE` | NEW | TFQ-1142 | `MAJ-TRICHOTOMY-EXHAUSTIVE` | PROVED_LEAN | **PROVED_PROSE** | lowered |

## Errata kept from the removed YAML register

The file `claim_ledger.yaml` was removed on 2026-12-11. These three notes are the errata it carried.

- **MAJ-ISING-BRAID-CHECK** (TFQ-1171, 2026-10-21). Monograph section 7.2 and ledger row MAJ-C7 present the Q(zeta_16) Ising braid identities as exact. The paper's Python check is floating point: `verify_yang_baxter_braid` builds complex numpy arrays with 1/sqrt 2 and tests `np.allclose(..., atol=1e-12)`, and `verify_quantum_dimensions` compares a float sqrt(2). F^2 = I and the hexagon are not checked in the paper code. Audited status OPEN for the exactness claim; the exact Majorana braid Yang-Baxter check is the crate twin MAJ-MAJORANA-BRAID-YB (TFQ-1172).
- **README-CLAIM-RANGE** (2026-10-21). The README described the claim ledger as MAJ-C1 through MAJ-C17. The ledger runs MAJ-C1 through MAJ-C20. Corrected in the README.
- **MAJ-LEAN-COVERAGE** (TFQ-1146/1154/1158/1161/1177-1179, 2026-10-21). Ledger rows MAJ-C11, C13, C15, C17, C18, C19 and C20 carry [VERIFIED] but their Lean declarations are definitional restatements, `rfl`, or Nat positivity facts (for C20 `multiterminal_crosstalk_channels_pos` gives M(M-1)/2 > 0 for M >= 4, not >= 6). The original labels are kept; the audited statuses are in the table.

## Absorbed source ledgers

On 15 December 2026 the other claim ledgers in this paper were removed. This file is the only claim ledger. Later the same day the manuscripts `the_majorana_problem.md` and `microsoft_majorana_problem.md` were absorbed into [paper.md](paper.md) and removed. Their definitions and formulas are in that reading edition. The section numbers below are the section numbers of the manuscripts as filed.

The removed files were `the_majorana_problem_claim_ledger.md` (19 September 2026), `qm_212_microsoft_majorana_problem_claim_ledger.md` (1 August 2026), `code/python/omega_engine_majorana/docs/tetron_homology_claim_ledger_20260805.md` (5 August 2026), and `code/python/omega_engine_majorana/docs/polynomial_algebraic_terminalization_of_finite_majorana_parity_verification_obstructions_claim_ledger.md` (29 July 2026). Their identifiers are the rows above: MAJ-C1 through MAJ-C20 together with QM_212-C1 through QM_212-C17, CLM-MJ-001 through CLM-MJ-006, and tetron rows A1 through F5. A `[VERIFIED]` label in a removed file is the label that file carried. Where the 21 October audit is lower, the audited column is the disposition. The TFQ notes for that audit remain under `dag/derivations/28_majorana/`.

### Monograph assessment, as filed on 19 September 2026

What the monograph supports, on its own terms: the $\mathbb{F}_2$ trichotomy and Gaussian elimination; equality of $\ell^1$ and $\ell^2$ on binary carriers; tetron fixtures with $\dim H^1 \in \{0,1,2\}$; generic $\Phi_1$ minimization as NP-hard syndrome decoding, with budget capping; analytical transfer envelopes for Lindblad poisoning, non-Markovian baths, and multi-terminal disorder, each keeping a positive model minimum that is not an unconditional physical lower bound; and the vocabulary that separates transport reports from algebraic obligations.

What it does not support: physical Majorana zero modes or topological memory in semiconductor-superconductor hardware; vendor claims of topological gap protection or fault-tolerant scaling; a solution of the generic fermion sign problem; or a universal gate set from Ising braiding alone.

The narrowest claim filed that day: for a declared finite complex over $\mathbb{F}_2$ with $d_1 \circ d_0 = 0$, the three residual classes are decidable in $O(n^3)$ bit operations and $\Phi_1$ bounds are computable by Gray-code traversal. A connection to a laboratory device needs a separate realization packet.

The next test still open from that list is a self-consistent 3D Poisson-Schrödinger solver for gate geometry, dielectric screening, and subband pinning. That obligation is `MAJ-OPEN-POISSON-SCHRODINGER` (TFQ-1183). The 8 December 2026 discharge of the exact Ising braid check, the odd-parity-cut dual, and the kernel/twist audits is recorded in MAJ-C7, MAJ-C15, and the change log. It does not close the device term.

### QM-212 controls, as filed on 1 August 2026

The QM-212 ledger counted 17 source-qualified claims and refused any upgrade to FOC ExactRepair, AuthorityEffect, PROVED, or a vendor endorsement. Its provenance was a rewrite of archive `023 - Majorana Topological QC/v003/majorana_topological_qc_v003.md`. `QM_212-C1` hardware realization stayed an open external term. Later evidence for the same identifiers is in the crosswalk above.

### Named checks from the 5 August tetron ledger

The tetron table above states the results. The removed ledger also named the checks.

| ID | Named check |
|---|---|
| A1 | `test_cochain_relation_holds`; mutation M7 |
| A2 | `test_dim_h1_matches_topology`, `test_dim_h1_agrees_with_euler_characteristic`; mutation M6 |
| A3 | `test_the_old_carrier_is_homologically_trivial` |
| A4 | `test_matches_brute_force_over_all_alpha` |
| A5 | `test_phi1_is_constant_on_a_cohomology_class`; mutation M2 |
| A6 | `test_representative_lies_in_the_coset`; mutation C4 |
| A7 | `test_class_coordinates_are_a_homomorphism`, `test_class_coordinates_are_constant_on_a_class`; mutation C5 |
| A8 | `test_torus_code_distance_is_min_of_the_two_extents`; mutation M4 |
| A10 | `test_analytic_census_matches_brute_force` |
| A11 | `test_capped_search_falls_back_and_never_claims_exactness`; mutations C1 and C2 |
| A12 | `test_ledger_rows_cover_every_terminal_and_replay` and the tamper tests |
| B1 | Tripwire `test_rref_already_attains_phi1_on_closed_residuals`. Held on 16 closed cosets of four small carriers. Not a theorem. A genus-2 carrier was the proposed next test and was not built. |
| B3 | Private-Majorana coupler plaquettes were not built. |
| F1 | `harmonic::tests::structure_matches_the_python_face` |
| F2 | `harmonic::tests::per_class_weights_match_the_python_face` |
| F3 | `harmonic::tests::matches_brute_force_over_all_alpha` |
| F4 | `classify::tests::capped_search_falls_back_and_never_claims_exactness` |
| F5 | The originating Rust note recorded 79 tests and eight killed mutations. |

Genus 2, a private-mode coupler model, a stronger exact search, a Rust timing harness, and a live cross-language run were left open in that ledger. The July terminalization ledger's six rows are CLM-MJ-001 through CLM-MJ-006 above, including the open formalization obligation CLM-MJ-005.
