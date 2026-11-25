---
series: Simplex Normal Forms Archive
date: 2026-11-15
authority_effect: None
certified_implies_authorized: false
---

# Simplicial, physical, and motion contracts

## Abstract

The largest draft region of the corpus is a family of physics contracts: Regge calculus, Lorentzian causal dynamical triangulations, lattice fermions, and relational clocks. Around them sit topological simplex form, motion bounds, relativistic light-cones, a zero-float runtime, and experimental quantum and agent-state forms. Two cochain contracts that the YAML marks as shape rather than physics are included here because they are not classical relvar forms. The Lean file `BQNF.lean` proves one algebraic identity used by this story, nilpotence of the discrete coboundary, and labels the rest of its development as a research program whose elaboration was not observed in that edit.

## 1. How the wiki frames the substrate

`wiki/Relational-Geometrodynamics-and-Physics-Substrate.md` is the long guide named from the home page. The home page's own list is discrete Regge calculus, Cayley-Menger positivity, the Schläfli identity, Lorentzian CDT foliation, Wheeler-DeWitt, Page-Wootters relational time, and fermion-sign forms. `wiki/Theory-and-Cochain-Substrate.md` asks the substrate for a nilpotent boundary, a Hodge decomposition, a zero rational duality gap, and Bianchi or Regge closure. `docs/PROJECT_STATUS.md` says proposed and admitted physics contracts remain subject to their stated assumptions.

## 2. Register

This table is every distinct contract whose family is `physics`, `topology`, `motion`, `relativistic`, `runtime`, `experimental`, or `query`, plus the non-classical members of `shape`.

| ID | Short | Theory | Verification | Status | True NF | Excluded anomaly |
| --- | --- | --- | --- | --- | --- | --- |
| `nf.ai.ascnf` | ASCNF | proposed | absent | draft | no | uncertified logic merges and contradictory agent narratives |
| `nf.cohomology.acnf` | ACNF | proposed | absent | deprecated | no | a caller that certifies the state it just generated under identical identity |
| `nf.experimental.7nf` | 7NF | experimental | absent | draft | no | observer-entangled fact assertion without explicit authority separation |
| `nf.experimental.bell_contextuality` | BellCNF | experimental | absent | draft | no | illicit_global_state; local_validity_laundered_into_global_authority |
| `nf.experimental.gauge` | XGauge | experimental | absent | draft | no | gauge drift |
| `nf.experimental.qm_classical` | QCNF | experimental | executable | active | no | conflating report loss, signed linear feasibility, positive Bell gluing, and purification |
| `nf.experimental.quantum_observer_ontology` | QONF | experimental | absent | draft | no | ontology_laundering; illicit_global_state; hidden_state_smuggling; unmeasured_property_laundering; branch_ontology_laundering; information_ontology_laundering |
| `nf.logic.qanf` | QANF | proposed | absent | draft | no | a search whose quantifier alternations or step count exceed the declared bound |
| `nf.motion.flow_control` | FCNF | proposed | absent | draft | no | silent stream loss lag reorder duplication or overflow while presenting a lane as exact |
| `nf.motion.horizon_emission` | HENF | proposed | absent | draft | no | claiming exterior emission preserves interior state authority without a horizon and loss ledger |
| `nf.motion.locality_lrb` | LRBNF | proposed | absent | draft | no | instantaneous global influence claim across a local finite graph |
| `nf.physics.bianchi_regge` | RBNF | admitted | absent | draft | no | discrete Riemann tensor antisymmetry violations, non-vanishing cyclic Jacobi sums, and unclosed bone boundary flux |
| `nf.physics.bqnf_regge` | BQNF-REGGE | admitted | absent | draft | no | silent under-invalidation of deficit angles and uncertified curvature reallocation during Pachner moves or metric deformations |
| `nf.physics.cdt_fermion_sign` | CDT-FSIGN-NF | admitted | absent | draft | no | un-isolated sign problem divergences, unverified determinant sign flips, unbounded fermion sign fluctuations, and conflation of statistical sign cancellation w… |
| `nf.physics.cdt_kd_doubling` | CDT-KD-DOUBLING-NF | admitted | absent | draft | no | un-isolated fermion species proliferation, broken boundary nilpotence d^2 != 0, non-idempotent spinor projections, and conflation of flat-space flavor reductio… |
| `nf.physics.cdt_matter_coupling` | CDT-MATTER-NF | admitted | absent | draft | no | gauge invariance violations under local vertex phase rotations, negative scalar Dirichlet energies, spurious backreaction collapse to unphysical branched polym… |
| `nf.physics.cdt_overlap_fermions` | CDT-OVERLAP-NF | admitted | absent | draft | no | un-isolated fermion doublers, broken Ginsparg-Wilson relation, violated Lüscher chiral invariance, non-integer index traces, and long-range non-local couplings… |
| `nf.physics.cdt_spectral_dimension` | CDT-SPEC-NF | admitted | absent | draft | no | non-stochastic transition matrices, non-monotonic return probabilities, negative spectral dimensions, and premature finite-size saturation masking intermediate… |
| `nf.physics.cdt_susy_witten` | CDT-SUSY-WITTEN-NF | admitted | absent | draft | no | fermion determinant sign fluctuations under exact supersymmetry, temperature dependence of the topological Witten index, un-cancelled excited state contributio… |
| `nf.physics.cdt_topological_charge` | CDT-TOPO-CHARGE-NF | admitted | absent | draft | no | non-integer topological charge indices, divergent unphysical instanton susceptibility, un-audited vacuum tunneling breaching the Wheeler-DeWitt Hamiltonian con… |
| `nf.physics.cdt_wick_mc` | CDT-WMC-NF | experimental | absent | draft | no | acausal move proposals, invalid analytical continuation outside the CDT domain, detailed balance violations, unaddressed non-ergodicity, and conflation of stat… |
| `nf.physics.cdt_zolotarev_overlap` | CDT-ZOLOTAREV-NF | established | absent | draft | no | un-isolated fermion doublers, sign-approximation errors on the absolute spectral interval, false certification from trivial GW residual solutions (R = I), unha… |
| `nf.physics.dfnf` | DFNF | experimental | executable | draft | no | Gribov ambiguity anomalies from non-injective gauge-fixing slices, spurious boundary edge-mode charges induced by cutting gauge orbits, Faddeev-Popov ghost pro… |
| `nf.physics.l1_constraint_closure` | L1CCNF | experimental | absent | draft | no | uncertified duality gaps, conflation of residual optimality with exact constraint closure, blind-spot constraint absorption into gauge, ungrounded non-abelian … |
| `nf.physics.lorentzian_cdt` | LCNF | established | absent | draft | no | closed timelike curves (CTCs), spatial slice foliation branching, unverified spatial Cauchy topology changes, and metric signature incompatibilities under Lore… |
| `nf.physics.pachner_lp_scaling` | L1PSNF | experimental | absent | draft | no | topology corruption under unchecked Pachner moves, Euler characteristic drift, uncertified LP duality gaps, and breach of empirical benchmark scaling targets |
| `nf.physics.pwnf` | PWNF | established | absent | draft | no | external Newtonian time injection, unentangled clock-system product states, misdiagnosis of unitary evolution from unnormalized conditional slices, unverified … |
| `nf.physics.rcnf` | RCNF | established | absent | draft | no | non-manifold vertex and hinge singularities, metric degeneracy, Gram matrix indefiniteness, negative dimension-signed Cayley-Menger determinants, and violated … |
| `nf.physics.rpcnf` | RPCNF | experimental | executable | draft | no | coordinate-drift update anomalies, spurious event duplication across coordinate charts, missing intersection events caused by coordinate transformations, and s… |
| `nf.physics.schlafli_nf` | SIDNF | established | absent | draft | no | spurious interior curvature variations violating the geometric Schläfli identity sum_{h in int} A_h d_epsilon_h = 0, unhandled boundary angle terms, and unqual… |
| `nf.physics.wdwnf` | WDWNF | established | absent | draft | no | spurious time evolution in isolated universe models, conflation of small residuals with exact kernel membership, unscaled operator norm vulnerabilities, un-nor… |
| `nf.query.spja` | SPJA | proposed | executable | draft | no | implicit aggregate evidence, unmodeled join multiplicity drift, conflation of non-null argument counts with total row counts, or untracked group migration |
| `nf.relativistic.lightcone` | LCNF | proposed | absent | draft | no | non-admissible causal ordering claims, conflation of logical consensus serialization with physical signal causality, and unquantified timestamp interval overla… |
| `nf.relativistic.time_sync` | CSNF | proposed | absent | draft | no | assuming global time is exact, treating overlapping uncertainty intervals as physical simultaneity, silent clock epoch resets, and conflating missing timing ev… |
| `nf.ddc.trace_merkle` | TMNF | established | executable | active | no | non-reproducible, un-receipted, out-of-order, or mutated execution steps committed to trace |
| `nf.runtime.mtnf` | MTNF | established | absent | draft | — | spurious interleaving redundancy anomaly where causally independent concurrent events are serialized in arbitrary permutations |
| `nf.runtime.zfnf` | ZFNF | established | executable | draft | no | a floating-point representation, a non-reduced rational, or an optimality claim without feasibility witnesses or whose primal and dual objectives differ |
| `nf.cochain.dhnf` | DHNF | established | absent | draft | no | treating a gradient update, a harmonic cycle, and a coexact curl as the same kind of cochain |
| `nf.ddc.hodge_canonical` | HCNF | established | executable | active | no | unseparated cochain defects where exact coboundary tension and irreducible harmonic cycle circulation are entangled without orthogonal decomposition |
| `nf.mssn.mssnf` | MSSNF | proposed | executable | draft | no | smuggled ambient container, untyped alphabet expansion, unverified level lift, unwitnessed diagonal self-loop under Rent Rule, and unearned semantic truth attr… |
| `nf.coda.tsnf` | TSNF | established | executable | draft | no | un-oriented vertex permutations, duplicate vertices in non-degenerate presentations, unverified boundary nilpotence, conflation of isolated boundary matrix inv… |
| `nf.ddc.context_boundary` | CBNF | established | executable | active | no | scope laundering and unmonitored carrier expansion where boundary dependencies are disguised as resolved defects |

The physics rows are draft. Theory status on those rows is experimental or proposed, not established, except where the table says otherwise. Two physics ids are marked executable: `nf.physics.dfnf` (dressing field) and `nf.physics.rpcnf` (relational point coincidence). The fermion-sign id `nf.physics.bqnf_fsign` is family `representation` in its YAML, so it appears in paper 05 rather than in this table. It is still the contract the physics narrative points at. Both on-disk copies mark it experimental, draft, and executable.

Topology contributes `nf.coda.tsnf` and `nf.ddc.context_boundary`, both established and executable. Runtime contributes trace-Merkle and zero-float rational form as established and executable, and Mazurkiewicz trace form as draft. The experimental family includes agent-state cohomology, a deprecated autopoietic cohomology (`nf.cohomology.acnf`), a seventh normal form, Bell contextuality, a gauge extension, the quantum-classical experiment (active, experimental, executable), the quantum observer ontology, and quantifier alternation. Query is the single selection-projection-join-aggregate form, proposed and marked executable.

The three non-classical shape contracts are discrete Hodge normal form (draft, verification absent), Hodge canonical normal form (active, established, executable), and minimal symbol system normal form (draft, proposed, executable).

## 3. What the Lean file declares

`lean4/research_programs/normal_forms/BQNF.lean` in anomalon at `703dd6de38ecd1b244f19811f2957f781538e687` is a Lean 4 file. Its header lists seven aims: witnessed difference before arithmetic, cochain exactness, repair as a transformation group, circulation of non-exact loops, insufficiency of a scalar mean under set insertion, incremental averages in a SUM-and-COUNT regime, and BQNF routing. The header names Lean `v4.35.0` and says elaboration was not observed in that edit. AuthorityEffect is None.

The file contains more than `d1_d0_cancellation`. Each group is a scoped claim in the Atlas. The declarations, and the axioms printed when they were printed, are listed in [`dag/derivations/bqnf/lean_signatures.json`](../../dag/derivations/bqnf/lean_signatures.json).

| Claim | Declarations in the file |
| --- | --- |
| `ext.bqnf.witnessed_difference` | `distinct_of_witnessed_difference` |
| `ext.bqnf.d1_d0_cancellation` | `d1_d0_cancellation` |
| `ext.bqnf.repair_laws` | `repair_composition`, `repair_identity`, `repair_preserves_d1`, `exact_repair_vanishes` |
| `ext.bqnf.circulation_obstruction` | `circulation_coboundary_zero`, `circulation_invariant_under_repairs`, `non_exact_circulation_unrepairable` |
| `ext.bqnf.scalar_mean_insufficiency` | `history_a_mean_initial`, `history_b_mean_initial`, `updated_means_distinct`, `report_insufficiency_scalar_mean` |
| `ext.bqnf.sum_count_examples` | `extended_representation_separates_fibers`, `extended_insert_sound_hist_a`, `extended_insert_sound_hist_b`, `extended_update_sound`, `extended_delete_sound`, `empty_sum_count_delete_is_refused` |
| `ext.bqnf.route_examples` | `zero_defect_preserves`, `exact_zero_circulation_is_not_the_zero_potential`, `balanced_edge_values`, `balanced_defect_has_zero_circulation`, `zero_potential_does_not_cancel_balanced_defect`, `obstruction_routes_to_extension`, `unextended_obstruction_retains_remainder` |

`d1_d0_cancellation` says that for an integer 0-cochain `f` and a triangle `t`, `d1 (d0 f) t = 0`. The coboundary is `f(tgt) - f(src)`. `repair_op` subtracts `d0 α` from a 1-cochain. That is the algebraic shape of the Repair route in paper 03. It is not a proof that the Python simulator, the Rust checker in this repository, or any physics YAML contract implements this function.

A later replay copied those bytes to `lean4/SimplexNf/ExternalBqnf.lean` (SHA-256 `655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e`, 10957 bytes) and ran `lake build` in this package on Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. That build completed with zero `sorry`. The axiom list is in [`dag/derivations/bqnf/receipts/lean_build.json`](../../dag/derivations/bqnf/receipts/lean_build.json). The original header is unchanged: elaboration was not observed in that edit. The receipt is for the vendored replay only. It does not discharge `bqnf.boundary_exactness` or `bqnf.boundary_repair_soundness`.

## 4. Rust and Python counterparts that are not the physics YAML

`cert_normal_forms` has modules `tsnf`, `micnf`, and `bqnf` beside `relational`. The parity fixture described in paper 08 exercises those three plus finite double-pushout rewriting. `omega_engine_pfp/.../topology.py` exposes `verify_tsnf` and `compute_smith_normal_form`. `quantum_forms.py` exposes `verify_micnf`. Those are simplicial and sign-cancellation checks. They are not checkers for the CDT, Regge, Schläfli, Wheeler-DeWitt, or Page-Wootters YAML contracts. The Rust plan `normal_forms_rust_checker.md` says the physics forms go to papers rather than into the one Rust checker it proposes, and it keeps `zfnf` as a check because a file contract for exactness already exists.

## 5. Motion and relativistic contracts

Flow control, horizon emission, and Lieb-Robinson locality are draft motion contracts with verification absent. Light-cone causality and clock synchronization are draft relativistic contracts with verification absent. They share short-name pressure with other contracts: both `nf.physics.lorentzian_cdt` and `nf.relativistic.lightcone` use the short name `LCNF` in the wiki home table. The ids, not the short names, are the keys.

## Sources

`wiki/Home.md`. `wiki/Relational-Geometrodynamics-and-Physics-Substrate.md`. `wiki/Theory-and-Cochain-Substrate.md`. The YAML files in the register. `BQNF.lean`. `cert_normal_forms/mod.rs`. PFP `topology.py` and `quantum_forms.py`. `docs/PROJECT_STATUS.md`. `normal_forms_rust_checker.md`.

---

## CDT, fermion-sign, and Lorentzian obligations entered

This addendum is for `atlas/archive/06-simplicial-physical-and-motion-contracts.md`. It records the local contracts and matching local wiki pages for the CDT, fermion-sign, Regge boundary-quotient, and Lorentzian CDT forms. Public wiki pin: https://github.com/dbccpage/simplex-normal-forms/tree/main/wiki . AuthorityEffect: None. `certified_implies_authorized: false` on every contract in this list. A physics narrative is not a proof. No `proof_obligations` key is present on any of these files, so no obligation was invented and none is entered as an open proof row.

`normal_forms/nf.physics.bqnf_fsign.yaml` and `normal_forms/bqnf/bqnf_fsign_contract.yaml` have the same id, `nf.physics.bqnf_fsign`, and the same SHA-256, `d41ecc96978fb4c92fa9a3e831bd6819e7bb748ba6256839f16723701f9eb126`. They are one obligation set, and that set is empty. The byte-disagreement id is not used. Family remains `representation`. `verification_status: executable` does not discharge an obligation, because none is declared. The physics wiki pages in this slice do not cite `normal_forms/nf.change.bqnf_fermion_sign.md`. Change-family obligations are not re-emitted here.

Three wiki canonical-YAML dumps disagree with the contract text by one wording site each. Those disagreements are source notes, not proofs: the fermion-sign formal statement says "supports" in the wiki and "proves" in both contract copies; the Regge non-claim says "does not ensure under declared assumptions" in the wiki and "does not guarantee" in the contract; the Lorentzian non-claim says "does not support" convergence in the wiki and "does not prove" convergence in the contract. The other nine canonical YAML fences match their contract files. Generated wiki section 5.4 tables on seven CDT pages repeat local route names where `canonical_terminal_map` sends those routes elsewhere. Those tables were not entered as obligations. The section 7 YAML on those pages still matches the contract map.

| ID | Status | Theory | Verification | Excludes anomaly |
| --- | --- | --- | --- | --- |
| `nf.physics.cdt_fermion_sign` | draft | admitted | absent | un-isolated sign problem divergences, unverified determinant sign flips, unbounded fermion sign fluctuations, and conflation of statistical sign cancellation with topological pairing invariants |
| `nf.physics.cdt_kd_doubling` | draft | admitted | absent | un-isolated fermion species proliferation, broken boundary nilpotence d^2 != 0, non-idempotent spinor projections, and conflation of flat-space flavor reduction with curved-space topological spin geometry |
| `nf.physics.cdt_matter_coupling` | draft | admitted | absent | gauge invariance violations under local vertex phase rotations, negative scalar Dirichlet energies, spurious backreaction collapse to unphysical branched polymer or crumpled phases, and loss of macroscopic 4D spectral dimension |
| `nf.physics.cdt_overlap_fermions` | draft | admitted | absent | un-isolated fermion doublers, broken Ginsparg-Wilson relation, violated Lüscher chiral invariance, non-integer index traces, and long-range non-local couplings caused by closing spectral gaps |
| `nf.physics.cdt_spectral_dimension` | draft | admitted | absent | non-stochastic transition matrices, non-monotonic return probabilities, negative spectral dimensions, and premature finite-size saturation masking intermediate scaling |
| `nf.physics.cdt_susy_witten` | draft | admitted | absent | fermion determinant sign fluctuations under exact supersymmetry, temperature dependence of the topological Witten index, un-cancelled excited state contributions, broken super-Wheeler-DeWitt constraints under unbroken supercharges, and un-audited spontaneous supersymmetry breaking |
| `nf.physics.cdt_topological_charge` | draft | admitted | absent | non-integer topological charge indices, divergent unphysical instanton susceptibility, un-audited vacuum tunneling breaching the Wheeler-DeWitt Hamiltonian constraint, and unabsorbable spatial curvature tears |
| `nf.physics.cdt_wick_mc` | draft | experimental | absent | acausal move proposals, invalid analytical continuation outside the CDT domain, detailed balance violations, unaddressed non-ergodicity, and conflation of statistical equilibrium with semiclassical gravitational convergence |
| `nf.physics.cdt_zolotarev_overlap` | draft | established | absent | un-isolated fermion doublers, sign-approximation errors on the absolute spectral interval, false certification from trivial GW residual solutions (R = I), unhandled intermediate spectral gaps, multishift solver nonconvergence, and un-deflated spectral collapse |
| `nf.physics.lorentzian_cdt` | draft | established | absent | closed timelike curves (CTCs), spatial slice foliation branching, unverified spatial Cauchy topology changes, and metric signature incompatibilities under Lorentzian Pachner surgery |
| `nf.physics.bqnf_regge` | draft | admitted | absent | silent under-invalidation of deficit angles and uncertified curvature reallocation during Pachner moves or metric deformations |
| `nf.physics.bqnf_fsign` | draft | experimental | executable | uncertified sign-free claims without explicit positive determinant or sign-reversing involution witness (AM-FSP-2) |

`contract_status` is draft on every row. `nf.physics.bqnf_fsign` is the pair of paths above, not a second id. `nf.physics.lorentzian_cdt` still shares the short name LCNF with `nf.relativistic.lightcone`; the id is the key, as section 5 of this paper already says. `nf.physics.cdt_susy_witten` and `nf.physics.cdt_topological_charge` also carry a top-level `authority_effect: None`.

# Regge, motion, runtime, and experimental obligations entered

Addendum for `atlas/archive/06-simplicial-physical-and-motion-contracts.md`. This file does not edit that paper. AuthorityEffect: None. certified_implies_authorized: false. The derivation DAG was not updated. An obligation stays OPEN when the contract says verification_status executable. depends_on is empty on every node in this slice. Hodge or Bianchi prose is not a proof edge.

Public pin: https://github.com/dbccpage/simplex-normal-forms/tree/main/wiki. Local files are pinned by SHA-256 on the intake nodes.

## Obligations entered

Four proof_obligations entries are OPEN nodes. None is discharged here.

- obl.henf.exterior_authority_soundness. Contract nf.motion.horizon_emission. Obligation id henf.exterior_authority_soundness. No section. Declared status deferred. Contract status draft. theory_status proposed. verification_status absent. Statement text: exterior authority is limited to emitted packets and declared finite lifts.
- obl.lrbnf.finite_locality_bound. Contract nf.motion.locality_lrb. Obligation id lrbnf.finite_locality_bound. No section. Declared status deferred. Contract status draft. theory_status proposed. verification_status absent. Statement text: finite propagation bound is sound for the declared graph metric and dependency radius.
- obl.zfnf.zero_float_optimality. Contract nf.runtime.zfnf. Obligation id zfnf.zero_float_optimality. Section 1. The Zero-Float Law and Exact Duality. Declared status theorem_shaped. Contract status draft. theory_status established. verification_status executable. The YAML names ref ../math/18_math_zero_float_law_and_exact_rational_lp_solvers.md and has no statement field. That ref is not a proof in this tree.
- obl.nf.experimental.7nf. Contract nf.experimental.7nf. The entry has no id. Declared status Experimental conjecture. No section. Contract status draft. theory_status experimental. verification_status absent. Item text: define executable observer-separation checks before any promotion from research status.

nf.motion.flow_control is not in that list. Its proof_obligations value is an empty list.

## Contracts with no obligation entry

Status, theory_status, and verification_status are the identity fields. excludes_anomaly is the purpose field, whitespace collapsed. proof_obligations is the key state, not an atlas status.

- nf.physics.bianchi_regge. status draft. theory_status admitted. verification_status absent. proof_obligations key absent. excludes_anomaly: discrete Riemann tensor antisymmetry violations, non-vanishing cyclic Jacobi sums, and unclosed bone boundary flux.
- nf.physics.dfnf. status draft. theory_status experimental. verification_status executable. proof_obligations key absent. excludes_anomaly: Gribov ambiguity anomalies from non-injective gauge-fixing slices, spurious boundary edge-mode charges induced by cutting gauge orbits, Faddeev-Popov ghost proliferation, and gauge-dependent state vector corruption.
- nf.physics.l1_constraint_closure. status draft. theory_status experimental. verification_status absent. proof_obligations key absent. excludes_anomaly: uncertified duality gaps, conflation of residual optimality with exact constraint closure, blind-spot constraint absorption into gauge, ungrounded non-abelian Bianchi claims, and false descent credits on non-manifold complexes.
- nf.physics.pachner_lp_scaling. status draft. theory_status experimental. verification_status absent. proof_obligations key absent. excludes_anomaly: topology corruption under unchecked Pachner moves, Euler characteristic drift, uncertified LP duality gaps, and breach of empirical benchmark scaling targets.
- nf.physics.pwnf. status draft. theory_status established. verification_status absent. proof_obligations key absent. excludes_anomaly: external Newtonian time injection, unentangled clock-system product states, misdiagnosis of unitary evolution from unnormalized conditional slices, unverified transfer operator non-unitarity, and unhandled zero-probability clock states.
- nf.physics.rcnf. status draft. theory_status established. verification_status absent. proof_obligations key absent. excludes_anomaly: non-manifold vertex and hinge singularities, metric degeneracy, Gram matrix indefiniteness, negative dimension-signed Cayley-Menger determinants, and violated triangle inequalities.
- nf.physics.rpcnf. status draft. theory_status experimental. verification_status executable. proof_obligations key absent. excludes_anomaly: coordinate-drift update anomalies, spurious event duplication across coordinate charts, missing intersection events caused by coordinate transformations, and substantivalist manifold point reification. The same file cites Heath's theorem in the invariant, the lossless-decomposition check, and the formal statement. That citation is not a proof_obligations entry. proved_in_this_tree false.
- nf.physics.schlafli_nf. status draft. theory_status established. verification_status absent. proof_obligations key absent. excludes_anomaly: spurious interior curvature variations violating the geometric Schläfli identity sum_{h in int} A_h d_epsilon_h = 0, unhandled boundary angle terms, and unqualified gauge-orthogonality claims on curved simplicial geometries.
- nf.physics.wdwnf. status draft. theory_status established. verification_status absent. proof_obligations key absent. excludes_anomaly: spurious time evolution in isolated universe models, conflation of small residuals with exact kernel membership, unscaled operator norm vulnerabilities, un-normalized complex wavefunctions, and unverified relational clock transitions.
- nf.cochain.dhnf. status draft. theory_status established. verification_status absent. family shape. proof_obligations key absent. excludes_anomaly: treating a gradient update, a harmonic cycle, and a coexact curl as the same kind of cochain.
- nf.cohomology.acnf. status deprecated. contract_status deprecated. theory_status proposed. verification_status absent. family experimental. proof_obligations key absent. alias_of nf.recursion.asrf. excludes_anomaly: a caller that certifies the state it just generated under identical identity. The deprecation note calls it a historical alias for Autopoietic Self-Reference Refusal Form, retained for inventory compatibility, and says it computes no cohomology groups. This slice does not revive it and does not add an obligation node.
- nf.motion.flow_control. status draft. theory_status proposed. verification_status absent. proof_obligations empty list. excludes_anomaly: silent stream loss lag reorder duplication or overflow while presenting a lane as exact.
- nf.runtime.mtnf. status draft. theory_status established. verification_status absent. proof_obligations key absent. excludes_anomaly: spurious interleaving redundancy anomaly where causally independent concurrent events are serialized in arbitrary permutations. qualifies_as_true_normal_form is false on a top-level quadrilateral. There is no definition block. Paper 06 printed an em dash in the true-NF column.
- nf.relativistic.lightcone. status draft. theory_status proposed. verification_status absent. short_name LCNF. proof_obligations key absent. excludes_anomaly: non-admissible causal ordering claims, conflation of logical consensus serialization with physical signal causality, and unquantified timestamp interval overlaps.
- nf.relativistic.time_sync. status draft. theory_status proposed. verification_status absent. proof_obligations key absent. excludes_anomaly: assuming global time is exact, treating overlapping uncertainty intervals as physical simultaneity, silent clock epoch resets, and conflating missing timing evidence with computational exhaustion.
- nf.experimental.bell_contextuality. status draft. theory_status experimental. verification_status absent. proof_obligations key absent. excludes_anomaly: illicit_global_state; local_validity_laundered_into_global_authority.
- nf.experimental.gauge. status draft. theory_status experimental. verification_status absent. proof_obligations key absent. excludes_anomaly: gauge drift.
- nf.experimental.qm_classical. status active. theory_status experimental. verification_status executable. proof_obligations key absent. excludes_anomaly: conflating report loss, signed linear feasibility, positive Bell gluing, and purification.

Every contract read here sets certified_implies_authorized false. None is a true normal form. dfnf, rpcnf, zfnf, and qm_classical declare verification_status executable. That declaration is not an atlas test result. zfnf is the only one of those four with an obligation, and that obligation stays OPEN.

## Name mismatches confirmed

wiki/Home.md regime 5 links three ids that have no contract file and no wiki page. The later catalog rows on the same page use the ids that exist. One prose row records the mismatch: `src.wiki.home_name_mismatches`. It does not invent a second contract.

- Guide name nf.physics.schlafli_regge. Existing contract nf.physics.schlafli_nf, short name SIDNF.
- Guide name nf.physics.wdw. Existing contract nf.physics.wdwnf, short name WDWNF.
- Guide name nf.physics.page_wootters. Existing contract nf.physics.pwnf, short name PWNF.

## Short-name collision, not a missing file

nf.physics.lorentzian_cdt and nf.relativistic.lightcone both use short_name LCNF. The first contract is not part of this extraction. Both files exist, so this slice does not emit a PROSE_ONLY node. The ids, not the short name, are the keys. lightcone has no proof_obligations entry.

## Citations that are not proof edges

wiki/Theory-and-Cochain-Substrate.md names Heath (1971), Fagin (1977), and Rissanen (1977) as reconstruction citations, and writes the cochain split c = d0 p + h + d1* q for nf.cochain.dhnf. Those sentences are not proofs in this tree. proved_in_this_tree false. dhnf has no proof_obligations entry, so no obligation node was created for the split.

wiki/Relational-Geometrodynamics-and-Physics-Substrate.md narrates discrete Bianchi identities, Schläfli variation, and Page-Wootters conditioning, and names Lean declarations in lean4/regge_wdw_core.lean. That path is not in this repository. The narration is not a proof edge. proved_in_this_tree false. nf.physics.bianchi_regge has no proof_obligations entry. The guide's page_wootters_evolution_step identifier is not a contract id.
