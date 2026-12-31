---
paper_id: ANA-057-NORMAL-FORMS
title: "Normal Forms Across Five Regimes: Classical Relational Decompositions, Boundary Quotients, Switching Laws, and Contract Demarcation"
version: v0.8.6
authority_effect: None
certified_implies_authorized: false
canonical_lean_root: fm/lean/NormalForms
lake_target: NormalForms
lean_toolchain: leanprover/lean4:v4.35.0
canonical_rust_crate: src/normal_forms
claim_ledger: paper_claim_ledger.md
lean_reference_map: paper_lean_reference_map.yaml
rust_reference_map: paper_rust_reference_map.yaml
change_log: paper_change_log.md
---

# Normal Forms Across Five Regimes

**AuthorityEffect:** None. `certified_implies_authorized: false`.

## Abstract

This paper consolidates the Omega Codex normal-forms program (`ANA-057-NORMAL-FORMS`) into one claim-indexed specification tying canonical Lean 4 modules ([`fm/lean/NormalForms/`](../../fm/lean/NormalForms/README.md)), an offline Rust checker crate ([`src/normal_forms/`](../../src/normal_forms/README.md)), and an audited flat YAML contract estate ([`normal_forms/`](normal_forms/root_normal_forms_index.yaml)) to the 112-contract catalog (`smplx.nf.contract.v0`). The record keeps 11 classical relational true normal forms strictly separated from 101 extended, operational, cochain, epistemic, and physics form contracts, and documents every countermodel, unresolved discrepancy, and open proof obligation alongside the claims that are currently mechanized or tested (`NF-01`–`NF-49`).

## 1. Scope Fences and Demarcation (`NF-01`, `NF-02`)

- **`NF-01` (Authority Fence):** Every contract envelope, Lean module, and Rust checker in this package carries `AuthorityEffect: None` and `certified_implies_authorized: false`. Deserialization in `src/normal_forms/src/contracts/mod.rs` rejects any `authority_effect` value other than `"None"`, and `validate_contract` emits `ContractViolation::AuthorityEscalation` if `certified_implies_authorized` is `true` at top level, in `certification`, or in `authorization`. A passing schema check, chase verdict, or Lean elaboration does not authorize execution, promotion, or external claims.
- **`NF-02` (Category Demarcation):** Only the 11 classical relational contracts (`1nf`, `2nf`, `3nf`, `eknf`, `bcnf`, `4nf`, `etnf`, `rfnf`, `sknf`, `5nf`, `6nf`) qualify as true relational normal forms (`qualifies_as_true_normal_form: true`). The remaining 101 distinct contract IDs (`0nf`, `nf2`, `dknf`, change, representation, observation, derivation, DDC, topology, runtime, and physics forms) declare `qualifies_as_true_normal_form: false` under the project's declared relational standard (section 10.1) and reconstruct via repairs, folds, ledgers, or boundary maps rather than project-join decompositions. `validate_contract` enforces this fence with `ContractViolation::CategoryConfusion`.

The 112 distinct contract IDs come from 113 contract documents under `dag/derivations/10_snf_retirement/contracts_json/` (excluding `_golden_nfs/` and 4 index manifests), with `nf.physics.bqnf_fsign` duplicated in two paths. Short names collide across the corpus — notably `LCNF` for both `nf.physics.lorentzian_cdt` and `nf.relativistic.lightcone` — so every claim and tool keys by full `nf.<domain>.<form>` ID.

## 2. Regime 1 — Data at Rest: Classical Relational Normal Forms (`NF-03`–`NF-07`, `NF-27`, `NF-37`)

- **`NF-03` (BCNF Implies 3NF Checker):** `NormalForms.bcnf_implies_3nf` in `fm/lean/NormalForms/NormalFormsCore.lean` checks that any caller-supplied list of non-trivial functional dependencies (FDs) passing `is_bcnf_compliant` also passes Zaniolo's `is_3nf_compliant`. The separation witness `R(Student, Course, Instructor)` with `{Student, Course} -> Instructor` and `Instructor -> Course` is tested in `src/normal_forms/tests/relational_tests.rs::student_course_instructor_3nf_true_bcnf_false`: 3NF holds because `Course` is prime, BCNF fails because `Instructor` is not a superkey, Bernstein 3NF synthesis is lossless and dependency-preserving, and the binary Heath split on `Instructor -> Course` is lossless but drops `{Student, Course} -> Instructor`.
- **`NF-04` (Chase Monotonicity and Full-Fixpoint Confluence):** `NormalForms.chase_partition_refinement_preserves_distinguished_row` and `chase_monotonicity_distinguished_row_exists` (`OWE-4377`) record monotonicity of distinguished-row existence under relation refinement. In Rust (`src/normal_forms/src/relational/chase.rs`), `ChaseOptions::full()` sets `early_exit: false` (per `RULE_NORMAL_FORMS_CHASE_001`). Exhausting `max_iterations` emits `ChaseStatus::BudgetUnknown` (`is_implied = None`) rather than a false non-implication. `minimal_cover_and_chase_confluence_with_early_exit_false` checks identical canonical cell partitions across all 6 permutations of a 3-FD set. Full Lean soundness and completeness of the chase algorithm remain open.
- **`NF-05` (Semantic 6NF Reduction):** `SnfRetirement.SixNf.trivial_jd_characterization` (`OWE-7005`) shows that semantic 6NF holds iff every lossless covering join dependency (JD) is trivial (using `Classical.choice` in that equivalence). For heading size at least 2, `sixNF_iff_not_maximal_holds` reduces 6NF to failure of the single maximal-proper projection family `{ H \ {a} : a ∈ H }`; `singleton_maximal_not_cover` records why heading size ≥ 2 is required. In Rust (`src/normal_forms/src/relational/six_nf.rs`), `check_6nf` refuses JDs whose heading differs from `schema.attributes` (`RelationalError::HeadingMismatch`).
- **`NF-06` (Finite-Countermodel Faithfulness and Subsingleton Failure):** `SnfRetirement.SixNfDomains.sixNF_of_faithful_finite_countermodel` interprets a faithful symbolic countermodel into `finiteFDModels fds`. Conversely, `not_sixNF_of_subsingleton` and `unit_finite_empty_fds_not_sixNF` show that singleton column domains force maximal-proper JD losslessness even with zero FDs. `src/normal_forms/tests/relational_tests.rs::six_nf_heading_mismatch_maximal_proper_and_subsingleton_boundary` checks both the 1-element violation and the 2-element passing control.
- **`NF-07` (0NF Parse-Soundness, Heath 1971, and Fagin 1977):** Promoted from temporary staging into canonical `fm/lean/NormalForms/RelationalDecompositions.lean` (`import Init`, zero axioms across all 7 printed theorems): `route0NF_sound`, `agreeOnB_eq_true_iff`, `satisfiesFDB_sound`, `fd_set_invariant`, `fd_implies_mvd`, `heath_lossless_join` (binary split `[X ++ Y, X ++ Z]` under `X -> Y`), and `fagin_mvd_lossless_join` (binary split `[X ++ Y, X ++ (H \ (X ++ Y))]` iff `X ↠ Y`). Rust counterparts live in `src/normal_forms/src/relational/decomposition.rs` and reject lossy splits with a spurious-tuple witness.
- **`NF-27` (`OPEN` — Remaining Classical Obligations):** Remaining classical obligations beyond `NF-37`, `NF-38`, and `NF-43` cover unconditional `5NF -> ETNF` without explicit `DomainCardWitness` terms (refuted by `unit5nfNotEtnfSchema`), general DKNF semantic completeness beyond the Bucket C scope of `NF-43`, and full chase soundness/completeness. Constructive Darwen–Date–Fagin (2012) `5NF -> ETNF` under `DomainCardWitness`, schema-level strict separations `cyclicSchema` (`4NF ⊄ ETNF`) and `paritySchema` (`ETNF ⊄ 5NF`), and reverse NF2 (`unnest` after `nest` on grouped flat relations) are in `NF-43`. Codd/Zaniolo 3NF and EKNF subsumption are in `NF-37`; higher spectrum inclusions and NF2 PNF `nest ∘ unnest` are in `NF-38`.
- **`NF-37` (`MECHANIZED_CANONICAL` — Codd/Zaniolo 3NF & EKNF Subsumption):** Canonical `fm/lean/NormalForms/ClassicalThreeNf.lean` (importing `RelationalDecompositions` only; zero `sorry`, zero `Classical.choice`, `#print axioms` on all 29 public theorems) discharges `obl.3nf.zaniolo_membership` (`twoNF_implies_1nf`, `threeNF_implies_2nf`, `codd_iff_zaniolo_3nf`, `codd_literal_iff_zaniolo_3nf`, `codd_literal_iff_zaniolo_3nf_semantic`), discharges `obl.eknf.subsumption_of_3nf` (`prune`, `prune_subset`, `prune_entails`, `prune_minimal_aux`, `minimize_fd_exists`, `bcnf_implies_eknf`, `eknf_implies_3nf`, `bcnf_implies_3nf_schema`), and establishes the concrete `R(Student, Course, Instructor)` strict 3NF-not-BCNF separation witness (`sci_is1nf`, `sci_is_3nf_zaniolo`, `sci_is_3nf_codd`, `sci_not_bcnf`).

## 3. Regime 2 — Data in Motion: Boundary-Quotient Normal Form (`NF-08`–`NF-14`)

- **`NF-08` (BQNF Slice and Independent Grouped SUM):** `SnfRetirement.BqnfSlice` establishes zero residual for `ω = d0 α`, zero 3-cycle circulation of coboundaries, potential exclusion from nonzero 3-cycle circulation, `d1 (d0 α) = 0` on declared chained faces, and `insert_agrees_with_recomputed_group_sum` — keeping `d1_d0_does_not_determine_group_sum` explicit so cochain nilpotence is never conflated with grouped SQL aggregation.
- **`NF-09` (Repair Laws, Mean Insufficiency, and Balanced Defect):** `SnfRetirement.ExternalBqnf` formalizes affine repair composition/identity, `d1t` and circulation invariance, report insufficiency of scalar mean `3` across `{1,5}` and `{2,3,4}` on inserting `9`, soundness of `(SUM, COUNT)` for insert/update/delete (empty delete refused), and the balanced defect `(1, -1, 0)` witness whose circulation is `0` yet whose residual under the zero potential is `1` (cancelled by potential `[0, 1, 0]`).
- **`NF-10` (Extrema Cochain and Deletion Routing):** `NormalFormsCore` (`OWE-4368`, `OWE-4369`) routes non-destructive deletion to `Repair` and destructive deletion without a cochain to `Recompute`. Scalar `maxL` collapses `[10, 9]` and `[10, 2]` while one deletion separates them (`scalar_max_fails_quotient_descent_witness_is_O`, zero axioms); `extremum2Cochain` separates that pair, and `two_deletion_obstruction` witnesses `[10, 9, 8]` vs. `[10, 9, 2]`.
- **`NF-11` (Quantile Sketch Tolerance Routing):** `NormalFormsCore` (`OWE-4370`) routes scaled integer quantile sketches to `Repair` iff non-empty and within tolerance, and to `Recompute` otherwise. This checks routing rules only, not estimator accuracy.
- **`NF-12` (Multigraph Exactness Checker):** `src/normal_forms/src/cochain/exactness.rs` (consolidating `code/rust/checks/checks_g03/bqnf_exactness.rs` with typed `ExactnessError`) returns either a verified vertex potential or a closed walk with nonzero signed circulation using checked `i64` arithmetic. Tested across the 5 shared fixtures plus parallel edges, nonzero self-loops, invalid endpoints, and `i64::MIN` reversal overflow refusal.
- **`NF-13` (Sign-Packet Exhaustive Routing):** `BqnfSignPacket` and `src/normal_forms/src/cochain/sign_packet.rs` implement 5-way exhaustive routing (`ExactRepair`, `ClosedResidual`, `OpenSignObstruction`, `SplitBrainRefusal`, `ClosureFailure`).
- **`NF-14` (`OPEN` — General BQNF Contract Obligations):** Contract obligations `bqnf.boundary_exactness` (section 6.1) and `bqnf.boundary_repair_soundness` (section 6.2) of `nf.change.bqnf` are discharged at Bucket C scope (finite directed multigraphs with a supplied validated spanning-forest witness) in `BqnfSpanningForestExactness` (`NF-44`); unbounded and infinite-complex forms remain open. Note: an older developer skill described BQNF as "BigQuery Normal Form"; the contract specification is Boundary-Quotient Normal Form. The finite CDC slice is implemented and tested in Rust under `NF-30` (missing before-image and corrupt payload refusal).

## 4. Regime 3 — Data in Representation: Canonicalizers and IR (`NF-15`, `NF-16`)

- **`NF-15` (Hitting-Profile Normal Form):** Sibling canonical module `fm/lean/Aleph/NormalForm.lean` (`A04`–`A07`) formalizes restricted-context observational equivalence (`equivL`), the complete hitting-profile invariant (`profile_complete_invariant`), the unique maximal saturated representative (`satL`, `sat_idem`, `sat_unique_maximal`), and the unrestricted observable-region recovery criterion (`full_recovery_iff`). Cross-referenced without copying.
- **`NF-16` (`MECHANIZED_CANONICAL` — AlephIR):** Promoted to `fm/lean/NormalForms/NormalFormsAlephIR.lean` with `import Init` only and `#print axioms` recorded for every public theorem: constructive `Canonicalizer`, `MasterNormalForm`, finite kernel-refinement decoder (`decodeFromFinite_correct`), BQNF update congruence, and certificate/authority separation (`mintAuthority`). Retired staging folder removed in `v0.7.0`.

## 5. Regime 4 — Data Under Observation: Epistemic, AONF, and EQNF (`NF-17`–`NF-19`)

- **`NF-17` (Observer-Relative Freshness):** `NormalFormsCore` (`OWE-4371`) defines the observer preorder `ObserverLeq` (`observer_leq_refl`, `observer_leq_trans`), scope-firewall precedence (`Refuse` before lag checks), missing-lag `ConservativeInvalidate`, SLA step routing, `observer_relative_monotonicity`, and `observer_relativity_asymmetry`.
- **`NF-18` (EQNF 2×3 Linear Kernel Invariance):** `NormalFormsCore.eqnf_kernel_quotient_invariance` (`OWE-4376`) checks that adding any vector in `ker(M)` preserves the output of a 2×3 integer linear map `M`.
- **`NF-19` (AONF Passage Contracts):** `SnfRetirement.PassageAndFaceContracts` (`OWE-7100`–`7103`, `OWE-7302`, over `Aleph.«1.1.0.0.137.PrimitivePassage»`) checks the two-rule disjunction at an active obstruction, proposal-without-execution license gating, licensed funded extension resolution, refusal inertness with absorbing halt, and declared triangle nilpotence.

## 6. Regime 5 — Simplicial, Cochain, Switching, and Runtime Substrate (`NF-20`–`NF-26`)

- **`NF-20` (Integral Cochain and F2 Triangle Laws):** `NormalFormLaws` establishes soundness, idempotence, and completeness for 2-coordinate integral cochains and 3-edge F2 triangle sign gauge classes, plus `odd_triangle_cannot_be_switched_positive` (zero axioms on all 5 triangle theorems).
- **`NF-21` (General F2 Spanning-Forest Switching `T1`–`T5`):** `SwitchingNormalForm` establishes soundness, forest-edge zeroing, idempotence, gauge invariance, completeness, chord bijection, class count identity (`|chords| + |V| = |E| + |roots|`), and cycle-parity obstruction criterion on finite graphs with loops, parallel edges, and multiple components (supplied `Forest` witness). Mirrored with witness validation (`validate_forest`) in `src/normal_forms/src/cochain/switching.rs`.
- **`NF-22` (`C_4` Orthogonality):** `NormalFormsCore.hodge_orthogonal_decomposition` (`OWE-4372`) checks `dotProduct4 (d0_cycle4 α0 α1 α2 α3) (harmonic_cycle4 k) = 0` on one directed 4-cycle. A general finite Hodge direct-sum decomposition remains open.
- **`NF-23` (BSS-NF and MIC-NF):** `NormalFormsCore` (`OWE-4373`, `OWE-4374`) covers single-edge F2 sign elimination and equal-weight opposite-sign Meron pair cancellation, mirrored with typed refusals (`InvalidSign`, `InvalidMeronSigns`) in `src/normal_forms/src/cochain/switching.rs`.
- **`NF-24` (ZFNF Exact Rationals and Gap Routing):** `NormalFormsCore` (`OWE-4375`) checks the integer gap step `dualObj - primalObj = 0 → primalObj = dualObj` and positive-gap escalation. `src/normal_forms/src/cochain/hodge_zfnf.rs` provides canonical reduced `ExactRat` with zero floats and consistent `i128::MIN` refusal (`RatError::OutOfDomainMin`). Full LP feasibility and duality optimality remain open.
- **`NF-25` (Contract Envelope and Corpus Audit):** `src/normal_forms/src/contracts/mod.rs` consolidates `smplx.nf.contract.v0` validation, closed 16-member `CanonicalTerminal`, `BoundaryRecord`, and live auditing across the 112 distinct corpus IDs (11 true NFs, 101 extended forms, 0 `AuthorityEscalation` or `CategoryConfusion` violations).
- **`NF-26` (`OPEN` — Corpus Proof Obligations):** Of the 62 declared contract proof obligations (60 `obl.*` + 2 `bqnf.obligation.*`) tracked in `docs/normal_forms/atlas_claim_ledger.md` and `dag/derivations/10_snf_retirement/`, 56 are mechanized in canonical Lean (15 at `v0.7.0` plus 41 discharged in `v0.8.0`–`v0.8.3` under `NF-43`–`NF-47`, several at stated Bucket C scope) and 6 remain open (`obl.narnf.boxed_law_two`, whose statement was supplied at `v0.8.2` under `NF-48` without a theorem proof, plus the 5 Bucket D obligations). Contract-level `verification_status: executable` declarations do not discharge atlas proof rows.

## 6b. Regime 6 — Added Subsystems & Full NF-IR Port (`NF-28`–`NF-36`)

- **`NF-28` (ROP — `FULL_PORT`):** Typed `RopResult` and structured `Refusal` carriers (`RefusalBuildError`) in `src/normal_forms/src/rop/`.
- **`NF-29` (Contracts — `BOUNDED_FINITE_SLICE`):** Live-corpus-aligned golden field checks, definitions, parser, v0/v1 validators, migration, catalog, totality, fail-closed `contract_paths_in`, and allowlisted SQL rendering in `src/normal_forms/src/contracts/`.
- **`NF-30` (Cochain repair — `BOUNDED_FINITE_SLICE`):** Explicit-op CDC replay with checked sums (`CDC_MISSING_BEFORE_IMAGE` and overflow refusal), validator, strict `fsign`, sales total, and S(n) form names in `src/normal_forms/src/cochain/repair.rs`.
- **`NF-31` (Relational extensions — `BOUNDED_FINITE_SLICE`):** MVD triviality/superkey, ETNF, RFNF and SKNF membership over a declared join dependency theory, a DKNF screen that never decides membership, PNF nest/unnest round-trip, GYO, temporal 6NF, and BCNF decomposition in `src/normal_forms/src/relational/extensions.rs`.
- **`NF-32` (Domain checks — `BOUNDED_FINITE_SLICE`):** ASRF guard, integer weight normalization, ledger key diff, finite topology closure, and checked level-index monotonicity in `src/normal_forms/src/domain/forms.rs`.
- **`NF-33` (Tower — `FULL_PORT`):** Grammar-000 parser, golden corpus and levels 0-8 validator in `src/normal_forms/src/tower/`, replayed on 125 packets pinned from the Python modules. Applications nested deeper than 512 are refused; Python stops near 1,000 with a `RecursionError`.
- **`NF-34` (NF-IR — `FULL_PORT`):** Full 7-file modular NF-IR subsystem in `src/normal_forms/src/ir/` (`value.rs`, `prng.rs`, `kernel.rs`, `subsumption.rs`, `wiring.rs`, `lowering.rs`, `mod.rs`): WDP/OBNF witness micro-kernel, FD/`CODA_MUR` lowering with sealed `LossLedger`, `decode_from_finite`, 13-arrow subsumption poset and dead-check elimination, commutative 7-level terminal severity semilattice, pure-`std` SHA-256 Merkle loss-chain custody, independent verifier guard, SQLite trigger DDL, seeded counterexample fixture synthesis, and strict scalar lowering (`tests/ir_{kernel,subsumption,wiring,lowering}_tests.rs`; canonical decoder owned by `NF-16`).
- **`NF-35` (Multi-hop — `BOUNDED_FINITE_SLICE`):** Lossless key-based project-and-rejoin, transport hop, monotone watermarks, sealed ledger verification, paid revenue, and typed evidence-only certificate binding status in `src/normal_forms/src/composition/multi_hop.rs`.
- **`NF-36` (AI/RAG/MCP — `BOUNDED_FINITE_SLICE`):** Structured WDNF Level 00 cut, structured OBNF collision, CODA_MUR token conservation and protected-determinant drop/collision/eviction checks, ASRF guard, and observer freshness gate in `src/normal_forms/src/ai/`.

## 6c. Regime 7 — Full Lean Staging Consolidation and Flat YAML Estate (`NF-38`–`NF-42`)

- **`NF-38` (`MECHANIZED_CANONICAL` — Higher Classical Spectrum & NF2 PNF):** `fm/lean/NormalForms/ClassicalHigherSpectrum.lean` (15 public theorems, 0 warnings, 0 `sorry`, 0 `Classical.choice`) establishes `sknf_implies_rfnf`, `rfnf_implies_etnf`, `etnf_implies_4nf`, `sixNF_implies_fiveNF`, `dknf_implies_fiveNF`, `fourNF_implies_bcnf`, `dknf_fd_fragment_iff`, the parity SKNF-not-5NF witness, the SJT 3NF-not-BCNF witness, and Schek & Scholl `nf2_nest_unnest_pnf`.
- **`NF-39` (`MECHANIZED_CANONICAL` — Cochain, Hodge, BSS-NF & MIC-NF):** `fm/lean/NormalForms/CochainHodgeAndFsp.lean` (21 public theorems, 0 warnings, 0 `sorry`, 0 `Classical.choice`) covers `ExactRat` equivalence, WIR lossless bridge (`obl.bridge.lossless_relvar_encoding`), GBQNF exact witness routing, MSS-N `K0` nilpotence, rational quotient idempotence, sign-switch involution/composition, Hodge orthogonality and uniqueness (`dhnf_decomposition_unique`), 2-simplex boundary nilpotence, BSS-NF walk holonomy and odd-cycle obstruction (`obl.bssnf.holonomy_soundness`), and MIC-NF involution cancellation (`obl.micnf.involution_cancellation_soundness`).
- **`NF-40` (`MECHANIZED_CANONICAL` — Derivation, Runtime & Contract Meta-Laws):** `fm/lean/NormalForms/DerivationAndRuntimeContracts.lean` (32 public theorems, 0 warnings, 0 `sorry`, 0 `Classical.choice`) covers the authority firewall, PFNF base identity (`obl.pfnf.base_retraction_invariance`), EQNF quotient factor uniqueness, `CODA_MUR` refusal laws, TBNF alphabet size 38, MSS-N level `-1` empty-string refusal, ASRF self-cert refusal, LLNF length reconstruction, `PDNF`/`APNF`/`RPNF`/`IRNF` obligations, LLM turn payload v1, immune gate, SQL student progression, additive insert delta, and byte-level 92-contract stem check (`all_contracts_valid_stems`, `[propext]` only).
- **`NF-41` (`MECHANIZED_CANONICAL` — BQNF Return Routing):** `fm/lean/NormalForms/BqnfReturnRouting.lean` (7 public theorems, 0 warnings, 0 `sorry`, 0 `Classical.choice`) promotes the seven unique return-routing theorems from retired `SimplexNf/ExternalBqnf.lean`.
- **`NF-42` (`SCOPE_FENCE` — Flat Audited YAML Contract Estate):** `atlas/ANA-010-NORMAL-FORMS/normal_forms/` contains 0 subfolders and 76 flat files: 74 unique `<nf.domain.form>.yaml` contracts, `normal_form_contract_schema.yaml`, and `root_normal_forms_index.yaml`. All 74 pass `_golden_nfs` Pydantic `NormalFormContract` validation (2026-12-30). 11 classical true normal forms set `qualifies_as_true_normal_form: true`; the other 63 do not. Contract kinds: `authority_contract: 1`, `bridge_contract: 1`, `evidence_contract: 6`, `form_contract: 52`, `normal_form_contract: 11`, `transformation_contract: 3`. Theory status: `not stated: 1`, `established: 16`, `proposed: 57`. Verification status: `not stated: 1`, `absent: 44`, `executable: 29`. No contract sets `authorized_by` or `certified_implies_authorized`.

## 6d. Regime 8 — Open-Obligation Discharge (`v0.8.0`–`v0.8.3`, `NF-43`–`NF-47`) and the Boxed-Laws Statement (`v0.8.2`, `NF-48`)

- **`NF-43` (`MECHANIZED_CANONICAL` — Classical Relational & Schema-Totality Closure):** `fm/lean/NormalForms/ClassicalRelationalClosure.lean` (66 public theorems; 100% `#print axioms`; 0 `sorryAx`, 0 `Classical.choice`) discharges the 1NF, 2NF, BCNF, 4NF and 5NF obligations, constructive Darwen–Date–Fagin (2012) `5NF -> ETNF` under explicit `DomainCardWitness` (`fiveNF_implies_etnf_of_domain_card`, `fiveNF_to_etnf_of_domain_card`) with necessity counterexample `unit5nfNotEtnfSchema` (`Is5NF ∧ ¬IsETNF`), schema-level strict separations `cyclicSchema_is4nf`/`cyclicSchema_not_etnf` (`4NF ⊄ ETNF`) and `paritySchema_is_etnf`/`paritySchema_not_5nf` (`ETNF ⊄ 5NF`), the NF2 reverse direction with a non-PNF counterexample, and Bucket C scoped DKNF and schema totality.
- **`NF-44` (`MECHANIZED_CANONICAL` — BQNF Spanning-Forest Exactness):** `fm/lean/NormalForms/BqnfSpanningForestExactness.lean` (35 public theorems; 100% `#print axioms`; 0 `sorryAx`, 0 `Classical.choice`) discharges boundary exactness and repair soundness at Bucket C scope (finite directed multigraphs, supplied validated spanning-forest witness), the pinned K0 specialization, the section 13.3 nilpotence bridge, and the receipt unverified firewall.
- **`NF-45` (`MECHANIZED_CANONICAL` — Simplicial Boundary Homology):** `fm/lean/NormalForms/SimplicialBoundaryHomology.lean` (19 public theorems; 100% `#print axioms`; 0 `sorryAx`, 0 `Classical.choice`) discharges Stokes nilpotence, coboundary repair soundness, the simplicial face identity for all `k` with boundary-squared vanishing via the signed-list chain realization, and Bucket C scoped Euler-Poincare with a verified 2-simplex instance.
- **`NF-46` (`MECHANIZED_CANONICAL` — Aleph Obligation Bridges):** `fm/lean/NormalForms/AlephObligationBridges.lean` (77 public theorems; 100% `#print axioms`; 0 `sorryAx`, 0 `Classical.choice`) discharges obligations 19-32 by upstream bridge or local finite-carrier proof, adding `bool_irrefl_symm_implies_cotrans` (`Fin 3` minimality for `cmPair02`), transitivity-vs-cotransitivity separations `neq_not_trans` (`Bool`) and `dir01_trans`/`dir01_not_cotrans` (`Fin 3`), and carrier-and-codomain isomorphism-invariant non-isomorphism `tied_minimizers_non_isomorphic` on `Fin 4` (`isoMinA`/`isoMinB`). Obligation 33 (`obl.narnf.boxed_law_two`) stays open (blocker corrected at `v0.8.1`; statement supplied at `v0.8.2` under `NF-48`).
- **`NF-47` (`MECHANIZED_CANONICAL` — Runtime, Security, Motion, Sheaf & LP Laws):** `fm/lean/NormalForms/RuntimeSecurityAndMotionLaws.lean` (82 public theorems; 100% `#print axioms`; 0 `sorryAx`, 0 `Classical.choice`) discharges obligations 34-42 with corrected contract IDs (`nf.security.efnf`, `nf.motion.horizon_emission`), `efnf_noninterference_derives_sound_projection` and `efnf_noninterference_multistep_commutation`, MSSN off-image retraction equivalence and report-collapse obstruction (`mssn_zero_cost_report_section_blocks_obstruction_resolution`), Bucket C scope on sheaf gluing (finite cover), rent-rule accounting (section 15 repair obligations), syntactic firewall (grammar recognition and semantic limits), finite locality (graph-metric propagation), HENF type-level `ContractAuthority.None` fence, and ZFNF exact-rational weak duality with `MatrixShape`/`WellShapedLP` certificates and worked rational LP witnesses (`zfnf_worked_example_zero_gap_optimal`, `zfnf_worked_example_positive_gap`; strong duality and Farkas existence stay out of scope).
- **`NF-48` (`MECHANIZED_CANONICAL` — Boxed Laws Statement):** `fm/lean/NormalForms/BoxedLawsStatement.lean` (11 public theorems; 100% `#print axioms`; 0 `sorryAx`, 0 `Classical.choice`) supplies the Lean statement TFQ-0510 records as its missing obligation. `SnTower` declares the stage elements, obstructions, realizations, and the `present` / `unresolved` / `forces` / `proposes` / `authorized` relations as parameters, and `BoxedLawOne`, `BoxedLawTwo`, and `BoxedLaws` state the two laws as named propositions. The laws are stated, not established as theorems, and `obl.narnf.boxed_law_two` stays `OPEN`: TFQ-0510 reads the laws as design rules, and the contract status `upstream_theorem` names an established upstream theorem, which a supplied statement is not. Mechanized around the statement: a model of both laws, one violation of each law, independence of the two laws as stated, `no_unresolved_no_growth` and `realization_alone_refused` as consequences of the laws taken as hypotheses, and `provenance_boxed_law_one_iff` showing the `NF-46` provenance-list form is a Law-1 instance. TFQ-0510's Lean witness field now points to this module. At `v0.8.6` the contract `nf.epistemic.nar_nf` declares the law `declared_upstream` instead of `upstream_theorem`, so the contract and TFQ-0510 agree that it is a design rule.
- **`NF-49` (`MECHANIZED_CANONICAL` — Permission Soundness Statement):** `PermissionSoundnessStatement.lean` states the precondition `obl.efnf.permission_soundness_precondition` of `nf.security.efnf`: `PermissionSound policy d pi` says that, under the policy in force at decision time `d`, two states have the same view exactly when they agree on every allowed key. `maskView` satisfies it. The identity view exposes a protected key, a constant view loses an allowed key, and masking with the data-time policy exposes a revoked key. The commutation square and permission soundness are independent. The row stays `OPEN`: the identity view refutes the general form, so each adapter needs its own check. 6 public theorems; axioms: none, `[propext]` or `[propext, Quot.sound]`.
- **Bucket D stays open:** `obl.eqnf.claim_hygiene_invariant`, `obl.efnf.permission_soundness_precondition`, `obl.rpnf.reading_of_admission_unresolved`, `obl.scnf.measures_are_declared_not_derived`, and `obl.nf.experimental.7nf` remain `OPEN` in `CoverageRegister.lean`, each with its exact blocker reason. Register totals at `v0.8.3` (after promoting 14 contract rows in `CoverageRegister.lean`): 221 entries, `117` `MECHANIZED_CANONICAL`, `1` `MECHANIZED_SIBLING_ALEPH`, `33` `TESTED_RUST_ONLY`, `70` `OPEN`; 56 of 62 obligations mechanized, 6 open.

## 7. Known Discrepancies and Open Items

1. **`BQNF` wording conflict:** An older developer skill calls BQNF "BigQuery Normal Form"; `nf.change.bqnf` specifies Boundary-Quotient Normal Form.
2. **Short-name collision (`LCNF`):** Both `nf.physics.lorentzian_cdt` and `nf.relativistic.lightcone` abbreviate as `LCNF`. Always reference full IDs.
3. **Duplicate contract file:** `nf.physics.bqnf_fsign` is stored in both `bqnf/bqnf_fsign_contract.json` and `nf.physics.bqnf_fsign.json`.
4. **Resolved `docs/normal_forms/gen/` collisions:** The three colliding contract pairs (`aonf`, `rpnf`, `provenance`) were resolved losslessly: the newer `# Draft declaration` copies hold the canonical `nf.*` filenames, and the three older copies are preserved under `reading_notes__nf.*` (zero `normal_forms__` filenames remain).
5. **Retired Lean staging:** All 9 files under `atlas/ANA-057-NORMAL-FORMS/lean4/` were promoted or confirmed canonical in `fm/lean/NormalForms/` and the staging directory was deleted in `v0.7.0`. Remaining unpromoted mathematical obligations (unconditional `5NF -> ETNF` without `DomainCardWitness`, general DKNF semantic completeness, full chase soundness/completeness) are tracked in `NF-27` and `CoverageRegister.lean`.
6. **Lean `v4.35.0` deprecation hints:** `SwitchingNormalForm.lean` emits 19 deprecation hints (`if_pos`/`if_neg`/`dif_pos`/`dif_neg`) and `SnfRetirement/ExternalBqnf.lean` emits 1 warning; `RelationalDecompositions.lean` emits 0 warnings.

## 8. Reproducibility Receipts

```powershell
# Canonical Lean 4 (cwd: fm/lean, toolchain: leanprover/lean4:v4.35.0)
lake build NormalForms
# Observed: exit 0, 40/40 jobs completed; 0 sorry/admit/custom axiom/native_decide/Classical.choice and 0 warnings across all 15 canonical modules added or promoted in v0.5.0–v0.8.3.
# RelationalDecompositions.lean (7 thms), ClassicalThreeNf.lean (29 thms): 0 warnings, 0 axioms.
# BqnfReturnRouting.lean (7 thms), ClassicalHigherSpectrum.lean (15 thms), CochainHodgeAndFsp.lean (21 thms),
# DerivationAndRuntimeContracts.lean (32 thms), ClassicalRelationalClosure.lean (66 thms),
# BqnfSpanningForestExactness.lean (35 thms), SimplicialBoundaryHomology.lean (19 thms),
# AlephObligationBridges.lean (77 thms), RuntimeSecurityAndMotionLaws.lean (82 thms),
# BoxedLawsStatement.lean (11 thms): 0 warnings, 0 sorryAx, 0 Classical.choice, 100% #print axioms (NF-43..NF-48: 290/290).

# Canonical Rust crate (cwd: repo root, rustc 1.99.0, offline)
cargo test --manifest-path src/normal_forms/Cargo.toml --offline
cargo test --manifest-path src/normal_forms/Cargo.toml --offline --release
cargo clippy --manifest-path src/normal_forms/Cargo.toml --offline --all-targets -- -D warnings
# Observed: 60 tests across 13 integration suites (ai_multi_hop_tests: 4,
# cochain_bqnf_tests: 4, cochain_relational_ext_tests: 6,
# cochain_switching_hodge_tests: 5, contracts_tests: 8,
# domain_composition_tests: 5, domain_tower_ir_tests: 5,
# ir_kernel_tests: 4, ir_lowering_tests: 3, ir_subsumption_tests: 2,
# ir_wiring_tests: 3, relational_tests: 5, rop_contracts_tests: 6),
# debug and release; clippy clean (0 warnings).
# Static scan of src/normal_forms/src/: 0 .unwrap(, 0 .expect(, 0 f32, 0 f64, unsafe only in #![forbid(unsafe_code)].
```

## 9. Claim Hygiene Quadrant

1. **What this paper supports:** Exact bindings between `NF-01`–`NF-48`, the 25 canonical Lean modules in `fm/lean/NormalForms/` (`lake build NormalForms`, 40/40 jobs, exit `0`, zero warnings, zero `sorryAx`, and zero `Classical.choice` across all 15 modules promoted or added in `v0.5.0`–`v0.8.3`, including 279 theorems in `NF-43`–`NF-47` and 11 statement theorems in `NF-48`, with 100% `#print axioms` coverage across `NF-43`–`NF-48` (290/290); warnings in the full build are the pre-existing deprecations in `SwitchingNormalForm.lean` and `SnfRetirement/ExternalBqnf.lean` only), the retired staging directory `atlas/ANA-057-NORMAL-FORMS/lean4/`, the audited flat YAML contract estate at `atlas/ANA-010-NORMAL-FORMS/normal_forms/` (0 subfolders, 52 files, 50/50 Pydantic-valid contracts, 0 non-classical `normal_form` overclaims, 0 hype hits), and the offline `src/normal_forms/` Rust crate (`60` falsifying tests across 13 suites, `CoverageRegister` accounting over `221` entries: `117` `MECHANIZED_CANONICAL`, `1` `MECHANIZED_SIBLING_ALEPH`, `33` `TESTED_RUST_ONLY`, `70` `OPEN`, and explicit `port_grade` accounting for all 81 `code/` files under `atlas/ANA-010-NORMAL-FORMS/`).
2. **What this paper does not support:** It does not establish full 1-to-1 behavioral parity for modules graded `BOUNDED_FINITE_SLICE`, does not discharge the 6 obligations that remain open at `v0.8.3` (`obl.narnf.boxed_law_two` and the five Bucket D obligations), the unscoped forms narrowed in `NF-14`, `NF-26`, and `NF-27` (unconditional `5NF -> ETNF` without `DomainCardWitness`, general DKNF semantic completeness beyond Bucket C scope, chase soundness/completeness, general Hodge direct-sum decomposition beyond the orthogonality/uniqueness structure, or strong LP duality), and grants no operational authority (`AuthorityEffect: None`, `certified_implies_authorized: false`).
3. **Narrowest defensible claim:** All 25 canonical Lean modules elaborate under `leanprover/lean4:v4.35.0` with no active `sorry` or custom axioms (the 15 promoted/new modules are warning-free with zero `Classical.choice`, and `NF-43`–`NF-48` carry `#print axioms` on 290/290 public theorems), `atlas/ANA-010-NORMAL-FORMS/normal_forms/` is a flat deduplicated set of 50 validated non-classical contracts plus schema and index with zero overclaims, and `src/normal_forms/` checks the declared finite invariants using checked integer/rational arithmetic, full-fixpoint chase (`early_exit = false`), and SHA-256 `LossLedger` tamper checks.
4. **Next test needed:** Restrict `IsSKNF` to irreducible join dependencies (ledger item `F21`), and check `PermissionSound` for the first view adapter that is put to use. The previous three items are closed in section 11.

## 10. Correction pass on the DAG promotions (2026-12-30)

This section replaces any earlier count of the DAG promotions. An earlier pass on the same day moved 34 rows of the [ANA-010 DAG](dag/derivation_dag.json) to `PROVED_LEAN` on the strength of a successful build. A build shows that a proof elaborates. It does not show that the theorem states the obligation. Each of the 34 rows was compared again: 22 stand and 12 returned to `OPEN`. The DAG now has 35 `PROVED_LEAN`, 40 `OPEN`, 43 `PROSE_ONLY`, 2 `ARCHIVED_UNREPLAYED` and 1 `TESTED_RUST` rows out of 121.

The [receipt](dag/derivations/bqnf/receipts/correspondence_2026_12_30.json) records, per row, the statement, contract, theorem names, signatures, transitive axioms, source hash, commands and limits. The comparison was made by the author of the change and has had no independent review. Allowed axioms are `propext` and `Quot.sound`.

Returned to `OPEN`:

| Row | Reason |
|---|---|
| `obl.6nf.trivial_jd_characterization` | the cited theorem uses Classical.choice, which the project does not allow |
| `obl.efnf.typed_commutation_square` | the obligation is indexed by time (Delta_t); the theorems cover one time-independent step |
| `obl.gbqnf.coboundary_repair_soundness` | the cited theorem assumes invariant preservation as a hypothesis, which is the thing to be shown |
| `obl.henf.exterior_authority_soundness` | declared deferred; the gate theorems hold by construction of the gate defined beside them |
| `obl.mssn.bqnf.receipt_unverified_firewall` | the cited theorems describe a three-state gate defined beside them; no theorem links it to the parser |
| `obl.mssn.radical_void_container_refusal` | the refusal holds by construction of the router; the cited section states input distinctions and no theorem |
| `obl.pdnf.morphism_class_initiality` | open upstream; which morphism class is meant was not recovered |
| `obl.pdnf.two_element_realization_classification` | the cited theorems classify apartness and symmetric irreflexive relations, not every irreflexive realization; the source statement was not recovered |
| `obl.rpnf.presentation_is_not_admission` | the theorem holds by construction of the fold defined beside it; the source statement was not recovered |
| `obl.scnf.first_separation_costs_two_items` | the source statement was not recovered; candidate: TFQ-0381 and WitnessedDifference.WdpBatch8 |
| `obl.scnf.item_count_measure_admits_tied_minimizers` | the source statement was not recovered; candidate: TFQ-0381 and WitnessedDifference.WdpBatch8 |
| `obl.scnf.lexicographic_measure_is_unique_up_to_isomorphism` | uniqueness is assumed through an injective tie-break; the source measure was not recovered |

Where `NormalForms.CoverageRegister` marks an entry mechanized, it records that a proof exists. The DAG status records that the proof was compared with the obligation. The two can differ, and they do for the rows above.

### 10.1 What "true normal form" means here

The 11 relational contracts qualify under this project's declared standard, `coda.normal_form_standard.v1`. That standard asks for a lossless relational reconstruction. It is not a definition of normal form in general. Mathematical normal forms, operational contracts such as BQNF, and verification policies are different kinds of object, and the other 63 YAML files are not claimed to be relational normal forms.

A schema-valid YAML file is not a verified transformation. The 74 files are contracts.

### 10.2 BQNF: verification, certification, authorization

`nf.change.bqnf` now states that the runtime must compute the obstruction class before it repairs, that an absent or unknown class is not zero, and what evidence each terminal route needs. No external certificate and no operational authority are claimed. General SPJA repair soundness stays `OPEN`.

### 10.3 Main DAG

The local DAG is not synchronized with [`dag/derivation_dag.json`](../../dag/derivation_dag.json). Local `obl.*`, `bqnf.*` and `ext.bqnf.*` rows now name their main rows in `main_dag_ids`, and `src/normal_forms/tests/dag_correspondence_tests.rs` checks that the names resolve and that the receipt records the current main status. Many rows that are `PROVED_LEAN` here are still `OWED` there. Three local rows have no main row: `bqnf.rust_exactness_checker`, `bqnf.simulator_replay` and `ext.bqnf.witnessed_difference`.

Still owed: register the `NormalForms` modules as main DAG nodes and close the matching `OWE-7xxx` rows; repair the old DAG checker workspace in `src/_archive_rust_files`, whose `core/` crates are missing; recover a Lean proof of `equal_history_replay`, which has none in this repository.

The `include_str` path in `Derivations/Reasoning/AgentFour/Remainder.lean` is repaired. The file was elaborated again on Lean `v4.33.0`, the toolchain of `dag/derivations/integration/agent4_grade_one_remainder/Remainder.json`: the 18 recorded theorems have the recorded axioms, and the source hash in that file is updated. `dag/taxonomy/lean_source_bindings.tsv` and 13 `dag/v2` nodes still record the old hash.

The receipt's `unresolved` block lists the rows that are `PROVED_LEAN` here and `OWED` in the main DAG, and the rows with no main row.

### 10.4 Historical references in the recovered contracts

The 24 recovered YAML files differ from their source JSON only in contract kind, hierarchy level, added non-claims, the shape of `carrier_realization` and the name of `gauge_metric`, plus the BQNF change above. Their references were kept as written.

| Reference | State |
|---|---|
| `docs/normal_form_audit.md` | now `atlas/ANA-320-FSP/docs/normal_form_audit.md` |
| `nf.coda.mur_transport.yaml`, `normal_form_contract_schema.yaml` | in `normal_forms/` |
| `coda_all_universe/...` (including `mssn_sn_tower/definitions.md` and the BQNF paper), `default_finite_obstruction_policy.yaml`, `geom.directed_graph_transition.v0.yaml`, `relnf.md`, `symbol_dictionary.md`, `1_normal_forms.md`, `test_normal_form_laws.py`, `bqnf_sign_evaluator.py`, `schema_pipeline.py`, `nf.genesis.wir.yaml` | not found in this repository |

Nothing was written to stand in for a missing file.

### 10.5 Commands and results for this pass

Lean `v4.35.0`. The exact Aleph module list and the export command are in the receipt under `commands`.

| Command | Result |
|---|---|
| `cd fm/lean && lake build NormalForms` | exit 0, 41 jobs; deprecation warnings in `SwitchingNormalForm.lean` and `SnfRetirement/ExternalBqnf.lean`, one unused-name warning in `Aleph/0.0.0.0.1.Mark.lean` |
| `cargo test --manifest-path src/normal_forms/Cargo.toml --locked` | 66 passed, 0 failed, 1 ignored (the extraction comparison) |
| `cargo clippy --manifest-path src/normal_forms/Cargo.toml --locked --all-targets -- -D warnings` | exit 0 |
| Pydantic `NormalFormContract` validation of the YAML files | 74 files, 0 failures (run outside the repository) |
| SHA-256 of each indexed YAML against `root_normal_forms_index.yaml` | 121 rows: 74 match, 0 differ, 47 have no file |
| `cd fm/lean && lake env leanchecker <18 modules in the receipt>` | exit 0 |
| `ALEPH_EXPORT_JSONL=... cargo test ... --test dag_correspondence_tests -- --ignored` | 1 passed: 147 declarations match a fresh `aleph-export-ir` run |

### 10.6 What the check refuses

The check refuses a missing or mistyped axiom census, a `PROVED_LEAN` row without a theorem and its declaration, a repeated identifier or declaration, a main-row match on a short name alone, and a receipt whose `main_dag_ids` differ from the row's. It does not decide that a theorem says what an obligation says, and passing it promotes nothing.

## 11. Closing the three follow-up items (v0.8.6, 2026-12-30)

The counts in sections 8 and 9 describe `v0.8.3` and are kept as that record.

1. **Boxed laws.** Reclassified. No upstream theorem exists and TFQ-0510 calls the laws design rules, so `narnf.boxed_law_two` is `declared_upstream`. A theorem is not available: `BoxedLawsStatement.lean` has a tower that violates each law. A checker would need a producer of stage records that name their forcing obstruction, and the repository has none.
2. **`nf.security.efnf`.** The obligation `efnf.permission_soundness_precondition` has a statement, in the contract and in Lean (`NF-49`).
3. **Rust parity.** Four functions in `relational/extensions.rs` disagreed with the `nf.classical.*` contracts and are corrected:

| Function before | Fault | Now |
|---|---|---|
| `is_etnf` | accepted a 3NF schema that is not in BCNF | `check_etnf` requires BCNF under the FDs and join dependencies together |
| `is_sknf` | accepted a join dependency with one superkey component; that is the ETNF test | `check_sknf` decides the FD-only theory and otherwise returns `Undecided` |
| `is_rfnf` | compared determinants and never read a join dependency | `check_rfnf` requires BCNF under the FDs and join dependencies together, and a superkey cover of the heading |
| `tsou_fischer_tree` | dropped dependencies implied through a removed attribute; for A→B, B→C on (A,B,C,D) it left (A,C,D), which is not in BCNF | `decompose_bcnf_tree` projects by closure |

`is_dknf` returned true from labels alone; `screen_dknf` never returns `Holds`, and a keyword hit is `Undecided`. `sn_dispatch` returned `Preserve` for forms it did not evaluate; `sn_form_is_known` only names them. `tower/` is now `FULL_PORT`. `contracts/{golden,parser}`, `cochain/repair` and the rest of `relational/extensions` stay `BOUNDED_FINITE_SLICE` (ledger item `F22`).

FDs and join dependencies can imply more than the FDs do alone. For AB→CD and the join dependency (ABC, CD), two tuples that share C must share D, so C→D holds and C is not a superkey. `CombinedTheory` chases two rows to find every such dependency, up to 12 attributes; above that the result is `Undecided`. A test compares ETNF and RFNF with their definitions over every relation on three binary attributes.

| Command | Result |
|---|---|
| `cd fm/lean && lake build NormalForms` | exit 0, 42 jobs |
| `cargo test --manifest-path src/normal_forms/Cargo.toml --locked` | exit 0, 85 passed, 1 ignored (it needs an AlephIR export) |
| `cargo clippy --manifest-path src/normal_forms/Cargo.toml --locked --all-targets -- -D warnings` | exit 0 |
| `python3 src/normal_forms/tests/data/tower_python_reference.py --check` | match, 125 packets |
