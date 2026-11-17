---
series: Simplex Normal Forms Archive
date: 2026-11-15
authority_effect: None
certified_implies_authorized: false
---

# Contract register

## Abstract

This register is one row for each distinct `identity.id` parsed from `normal_forms/**/*.yaml`, excluding index files and the golden schema files. It is the table behind papers 02 through 06. Anomaly text is truncated. The YAML file remains the definition.

## Counts

- YAML contract documents parsed: 113
- Distinct ids: 112
- Wiki pages named `nf.*.md`: 112
- `identity.status`: {'active': 24, 'draft': 87, 'deprecated': 1}
- `theory_status`: {'established': 48, 'proposed': 42, '—': 2, 'experimental': 11, 'admitted': 9}
- `verification_status`: {'executable': 35, 'absent': 75, '—': 2}
- `qualifies_as_true_normal_form: true`: 11

Duplicate files:

- `nf.physics.bqnf_fsign` is stored in `normal_forms/bqnf/bqnf_fsign_contract.yaml`, `normal_forms/nf.physics.bqnf_fsign.yaml`

The status, theory, and verification totals match the census in `docs/PROJECT_STATUS.md` dated 2026-11-02. See paper 00. Matching totals are not a second census and not a test run.

## Register

| ID | Short | Theory | Verification | Status | True NF | Excluded anomaly |
| --- | --- | --- | --- | --- | --- | --- |
| `nf.ddc.terminal_partition` | TPNF | established | executable | active | no | post-terminal mutation, continuation past halting criteria, or conflating routing terminal verdicts with sovereign authority |
| `nf.bridge.wir_relvar` | WIR-Relvar Bridge | proposed | absent | draft | — | uncontracted domain introduction, phantom carrier projection, un-witnessed attribute promotion |
| `nf.change.bqnf` | BQNF | proposed | absent | draft | no | silent under-invalidation / uncertified local repair during incremental maintenance |
| `nf.change.bqnf_fermion_sign` | BQNF-FSIGN | proposed | executable | active | — | uncertified sign cancellation or laundering exponential sign variance into gauge without an explicit involution witness |
| `nf.change.rational_quotient` | RATIONAL_QUOTIENT | proposed | executable | active | — | Different representatives of a declared equivalence class appearing as distinct normal representatives |
| `nf.change.sign_switching` | SIGN_SWITCHING | proposed | executable | active | — | Different representatives of a declared equivalence class appearing as distinct normal representatives |
| `nf.coda.gbqnf` | GBQNF | established | executable | draft | — | unclassified state drift, silent non-commuting transformations, or uncertified local patching without coboundary exactness |
| `nf.mssn.bqnf` | MSSN-BQNF | proposed | executable | draft | no | uncertified local repair / unverified coboundary lift during MSS-N level transitions and cycle repairs |
| `nf.coda.mur_transport` | coda_mur | proposed | absent | draft | no | gauge drift across representations, unverified descent divergence, bypassed target validation, unrecorded field erasure, and unauthorized semantic laundering |
| `nf.pfp.pfnf` | PFNF | established | executable | draft | no | counterfeit proposals that silently corrupt base state, inflate defect cochains, or bypass retraction verification |
| `nf.compilation.cpnf` | CpNF | — | — | draft | no | a compile step that changes meaning without a declared ledger entry |
| `nf.derivation.aonf` | AONF | established | executable | draft | — | acting at an obstruction that was never shown to be active, or selecting one arm of a tie without declaring the selection |
| `nf.derivation.apnf` | APNF | established | absent | draft | — | non-cotransitive distinctions and relations where indistinguishability fails to form an equivalence relation |
| `nf.derivation.ignf` | IGNF | established | absent | draft | — | permutation gauge redundancy anomaly where identical relational topologies are represented redundantly across symmetric group orbits |
| `nf.derivation.irnf` | IRNF | established | absent | draft | — | floating-point rounding drift anomaly and redundant arbitrary scalar representations of equivalent projective rays |
| `nf.derivation.lsnf` | LSNF | established | absent | draft | — | unrepresented attachment anomaly, retroactive index clamping, and inverted simplex boundary orientations |
| `nf.derivation.obnf` | OBNF | established | executable | draft | — | an obstruction asserted without naming the law it obstructs |
| `nf.derivation.pdnf` | PDNF | established | executable | draft | — | an asserted difference that carries no witness or no consequence |
| `nf.derivation.rpnf` | RPNF | established | executable | draft | — | a regime asserted without a history that reproduces it, or a state change attributed to a presentation |
| `nf.derivation.scnf` | SCNF | established | executable | draft | — | a minimum reported without the measure that made it minimal, or a tie silently resolved |
| `nf.derivation.sernf` | SERNF | established | executable | draft | no | broken retraction where a lifted presentation cannot be retracted down to the identical prior state |
| `nf.ontology.ainf` | AINF | proposed | absent | draft | no | symmetry breaking and invariant leakage during structural lift |
| `nf.wdp.wdnf` | WDNF | established | executable | draft | no | ghost distinctions asserted without an explicit witness pair or on carriers of size less than two |
| `nf.coda.eqnf` | EQNF | established | executable | draft | — | authority laundering, ungrounded hype verbs, promotion of implementation tests to universal mathematical theorems, and arbitrary breaking of tied minimal models |
| `nf.epistemic.authority` | ANF | proposed | absent | draft | no | availability mistaken for truth |
| `nf.epistemic.cnf` | CNF | proposed | absent | draft | no | context smuggling |
| `nf.epistemic.efnf` | EFNF | established | absent | draft | — | external state leakage anomaly where unrepresented metadata affects operational verdicts, and non-retractive world extensions |
| `nf.epistemic.enf` | ENF | proposed | absent | draft | no | omniscience fiction |
| `nf.epistemic.freshness` | FNF | proposed | absent | draft | no | timeless truth |
| `nf.epistemic.location` | LNF | proposed | absent | draft | no | ghost locality |
| `nf.epistemic.nar_nf` | NAR-NF | established | executable | draft | no | shadow-authority leakage where downstream mathematical realizations R(S(n)) inject unforced structure into Genesis |
| `nf.epistemic.observer` | ObsNF | proposed | absent | draft | no | observer overreach |
| `nf.epistemic.odnf` | ODNF | proposed | absent | draft | no | frame-free global sameness claims |
| `nf.epistemic.onf` | ONF | proposed | absent | draft | no | agent laundering |
| `nf.epistemic.pvnf` | PvNF | proposed | absent | draft | no | authority hallucination |
| `nf.epistemic.replica` | RNF | proposed | absent | draft | no | false sameness |
| `nf.epistemic.snnf` | SnNF | proposed | absent | draft | no | unlocatable survivability |
| `nf.epistemic.state` | StNF | proposed | absent | draft | no | scalar state fiction |
| `nf.ddc.dual_witness` | DWNF | established | executable | active | no | primal-only defect claims without dual circulation certificates, or unprincipled tie-breaking overriding primary defect worsening |
| `nf.ddc.refusal_receipt` | RRNF | established | executable | active | no | untyped failure states, unhandled execution crashes, state-mutating refusals, or unconstrained retry loops |
| `nf.evidence.cdc` | CDCEF | proposed | absent | draft | no | uncertified write events |
| `nf.evidence.certificate` | CertF | proposed | absent | draft | no | uncertified representation transport |
| `nf.evidence.ddanf` | DDANF | proposed | absent | draft | no | a trace that cannot be replayed to the same state hashes and the same defect vectors |
| `nf.evidence.loss_ledger` | LLF | proposed | absent | draft | no | unledgered erasure |
| `nf.evidence.provenance` | ProvF | proposed | absent | draft | no | unprovenanced tuple derivation |
| `nf.operational.schema-totality` | SQL-TOTAL | — | — | active | no | Null identity, vacuous coverage, duplicate or foreign candidates, and unverified reconstruction. |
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
| `nf.recursion.asrf` | ASRF | proposed | absent | draft | no | self-certification cycles where an actor certifies an artifact it produced, collusive identity masquerading, and cycles in the evaluation call graph |
| `nf.relativistic.lightcone` | LCNF | proposed | absent | draft | no | non-admissible causal ordering claims, conflation of logical consensus serialization with physical signal causality, and unquantified timestamp interval overla… |
| `nf.relativistic.time_sync` | CSNF | proposed | absent | draft | no | assuming global time is exact, treating overlapping uncertainty intervals as physical simultaneity, silent clock epoch resets, and conflating missing timing ev… |
| `nf.fsp.bssnf` | BSS-NF | proposed | absent | draft | no | a Monte Carlo sign problem that a diagonal sign gauge removes |
| `nf.fsp.micnf` | MIC-NF | proposed | absent | draft | no | an identity map presented as a sign reversal, a same-sign pairing presented as cancellation, and a pairing of the whole configuration space that erases the par… |
| `nf.physics.bqnf_fsign` | BQNF-FSIGN | experimental | executable | draft | no | uncertified sign-free claims without explicit positive determinant or sign-reversing involution witness (AM-FSP-2) |
| `nf.representation.dbcnf` | DBCNF | established | absent | draft | no | storing several rotations of one cycle as if they were different orbits, ambiguous necklace canonicalization, and conflation of periodic powers with strictly a… |
| `nf.representation.tbnf` | TBNF | proposed | absent | draft | no | a wire string that contains whitespace, a non-printable character, or a token outside the declared alphabet, and a string with two prefix readings |
| `nf.ddc.trace_merkle` | TMNF | established | executable | active | no | non-reproducible, un-receipted, out-of-order, or mutated execution steps committed to trace |
| `nf.runtime.mtnf` | MTNF | established | absent | draft | — | spurious interleaving redundancy anomaly where causally independent concurrent events are serialized in arbitrary permutations |
| `nf.runtime.zfnf` | ZFNF | established | executable | draft | no | a floating-point representation, a non-reduced rational, or an optimality claim without feasibility witnesses or whose primal and dual objectives differ |
| `nf.security.efnf` | EFNF | proposed | executable | draft | no | untyped projection drift, unverified policy adapters, conflation of data time with authorization time, or treating algebraic commutation as an autonomous autho… |
| `nf.classical.0nf` | 0NF | established | executable | draft | no | none |
| `nf.classical.1nf` | 1NF | established | absent | active | yes | hidden nested structure / repeated groups / non-atomic attribute domains |
| `nf.classical.2nf` | 2NF | established | absent | active | yes | partial functional dependency of a non-prime attribute on a proper subset of a candidate key |
| `nf.classical.3nf` | 3NF | established | executable | active | yes | a non-prime attribute transitively dependent on a candidate key |
| `nf.classical.4nf` | 4NF | established | absent | active | yes | a non-trivial multivalued dependency whose determinant is not a superkey |
| `nf.classical.5nf` | 5NF | established | absent | active | yes | a join dependency that is not implied by the candidate keys |
| `nf.classical.6nf` | 6NF | established | executable | active | yes | a non-trivial join dependency, including independent properties of one key that can be projected apart and joined back |
| `nf.classical.bcnf` | BCNF | established | absent | active | yes | a functional dependency whose determinant is not a superkey |
| `nf.classical.dknf` | DKNF | established | absent | active | no | general integrity constraints not logically implied by domain constraints and key constraints alone |
| `nf.classical.eknf` | EKNF | established | absent | draft | yes | elementary key dependency anomaly where an elementary non-key determinant violates BCNF without elementary key attribute defense |
| `nf.classical.etnf` | ETNF | established | absent | active | yes | partial tuple redundancy under functional dependencies and full tuple redundancy under join dependencies in legal instances |
| `nf.classical.nf2` | NF2 | proposed | absent | draft | no | a hierarchical grouping that cannot be recovered after flattening, or a repeating group hidden in an undeclared scalar |
| `nf.classical.rfnf` | RFNF | established | absent | active | yes | redundancy from join dependencies whose superkey components do not cover the heading |
| `nf.classical.sknf` | SKNF | established | absent | active | yes | join dependencies with non-superkey components |
| `nf.cochain.dhnf` | DHNF | established | absent | draft | no | treating a gradient update, a harmonic cycle, and a coexact curl as the same kind of cochain |
| `nf.ddc.hodge_canonical` | HCNF | established | executable | active | no | unseparated cochain defects where exact coboundary tension and irreducible harmonic cycle circulation are entangled without orthogonal decomposition |
| `nf.mssn.mssnf` | MSSNF | proposed | executable | draft | no | smuggled ambient container, untyped alphabet expansion, unverified level lift, unwitnessed diagonal self-loop under Rent Rule, and unearned semantic truth attr… |
| `nf.coda.tsnf` | TSNF | established | executable | draft | no | un-oriented vertex permutations, duplicate vertices in non-degenerate presentations, unverified boundary nilpotence, conflation of isolated boundary matrix inv… |
| `nf.ddc.context_boundary` | CBNF | established | executable | active | no | scope laundering and unmonitored carrier expansion where boundary dependencies are disguised as resolved defects |
| `nf.ddc.lift_ledger` | LNLF | established | executable | active | no | unlicensed dimension expansions, broken step adjacency in multi-step descent/lift chains, or unresolved empty ledgers |
| `nf.ddc.loss_ledger` | LLNF | established | executable | active | no | silent dimension truncation and unwitnessed degree-of-freedom loss during representation coarsening |
| `nf.representation.gnf` | GNF | proposed | absent | draft | no | gauge drift, unverified loss of protected authority fields under representation rewrites, semantic divergence masked by byte hashes, and unrecorded schema proj… |

## Reading rule

`verification_status: executable` means the identity block declares an executable check. It does not mean this paper ran that check. `verification_status: absent` means the contract declares that it has none. `theory_status: established` is a classification of the mathematical source, and for the physics and experimental rows it is often `experimental` or `proposed` instead. Short names collide. The Lorentzian CDT contract and the light-cone contract are both abbreviated `LCNF` on `wiki/Home.md`. Use the id.

## Sources

Every `normal_forms/nf.*.yaml` file, `normal_forms/bqnf/bqnf_fsign_contract.yaml`, and `normal_forms/nf.operational.schema-totality.yaml`. Golden files `normal_forms/_golden_nfs/standard.yaml` and `normal_forms/_golden_nfs/normal_form_definitions.yaml` set the quadrilateral vocabulary and are not rows. `normal_forms/nf.*.md` is the treatise for each id. `normal_forms/nf.*.svg` is the diagram for each treatise.
