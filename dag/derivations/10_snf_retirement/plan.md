# Plan: retire simplex-normal-forms into Omega Codex

Read on 2026-11-16. Branch `claude/project-thread-fbz47s`, base `2d0b4ca302e5de4a207d7a393d41955a83eb9a82`. The source repo is read-only. This file assigns inventory rows. It adds no DAG node, Lean module, Rust check, or ledger claim row.

Inventory rows: 511. Recount of the eight TSV files: atlas 16, code 10, dag 22, lean4 8, normal_forms 432, root 7, scripts 3, tests 13. Scope is the files tracked at source HEAD 17a9adf; paths deleted earlier in source history are not inventoried. `evidence/baseline_counts.json` records 3220 nodes, 526 Lean modules, and 13370 theorems at base 2d0b4ca3. Those figures stay as the baseline.

Preexisting notes, all read before this plan:

- `preexisting/atlas.md`. Six headings in the Omega archive state a BCNF or Heath criterion. None of them cites a DAG node.
- `preexisting/code.md`. No file under `lean4/` or `code/rust/` implements a simplex-normal-forms claim. Hit count 0.
- `preexisting/pr30.md`. Pull request 30 carries no node that states a simplex contract. The gaps to link, not restate, are OWE-3540 and OWE-3541.
- `preexisting/dag.md`. Fifty-four search hits. They are not permission to treat those nodes as the simplex claim. The statements to link are the ExternalBqnf obligations named below.

The source graph composes 121 records: 60 `obl.*`, 43 `src.*`, 10 `bqnf.*`, 7 `ext.*`, and 1 `evidence.*`. A record becomes an Omega node only under the rules in this file. A wording note, a deploy note, or a count note is a receipt with `none` and a reason.

## Rules for every later milestone

Follow `AGENTS.md` and `CONTRIBUTING.md`. Do not delete Omega files. Do not edit `review_checkpoints`, hashed archives, or any path listed by a `SHA256SUMS` file (`git ls-files` to find the lists). After the milestone those sums still verify. Do not bulk-copy the source tree. Add no Python file and run no Python. Receipt each `.py` path. Do not copy the source `lean-toolchain` over the worktree pin. The worktree pin stays `leanprover/lean4:v4.33.0`. Lean core only. No Mathlib. Allowed axioms are `propext` and `Quot.sound` only. No `Classical.choice`, no `sorry`, no `sorryAx`, and no new axiom, including indirect use through core `Rat` lemmas, `grind`, `decide` on classical props, or `Finset` choice. Rewrite by hand if a lemma pulls a banned axiom. Run `#print axioms` on every theorem in every new module.

Buckets are DERIVED, OWED, and IMAGINED. Use DERIVED with `status_detail` `LEAN4_AND_RUST_VERIFIED` only when this worktree has built the module, the axiom report is clean, a Rust check exists, and the receipt binds the source hash. Otherwise the bucket is OWED. Use IMAGINED only when the source does not pin a concrete obligation. A ledger row must stay off the claim-hygiene word list in `code/rust/checks/checks_g03/textscan.rs`. Do not put a banned word in a title, statement, or link note. A source path that contains a banned word stays in the receipt table.

Scan `dag/derivation_dag.json` before allocating an id. On this date the ranges DER-10000 through DER-10499 and OWE-7000 through OWE-7999 are empty, so the next id in each range is the start of that range. Take the next free id inside the milestone block below. Never reuse an id that appears anywhere in the file. Do not create or edit nodes in DER-9161 through DER-9166, DER-9300 through DER-9699, DER-9700 through DER-9799, or OWE-3000 through OWE-6999. An existing node may be named as an anchor. Do not change that node statement, bucket, proofs, or body. Leave existing links alone. New link direction is from the earlier node to the later node, with a non-empty note. Do not insert a new node into a spine path.

Keep new nodes off codex spine rungs R1 through R7. Place contract obligations and other intake nodes on band `B-INTAKE`, cochain slice nodes on `B-GEO`, and physics-contract nodes on `B-PHYS`. Do not edit rung text. If `dag/codex_spine.json` gains assignments, regenerate `dag/derivations/08_spine/codex_spine.md` with `cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g08 --bin generate_codex_spine`. Do not hand-edit that generated page.

Copy the live node shape from `dag/derivation_dag.json`: `id`, `code`, `bucket`, `status_detail`, `layer`, `title`, `statement`, `artifacts`, non-empty `research_map_refs`, and non-empty unique `unpriced_inputs_or_admissions`. OWED intake nodes take admission `snf_retirement_intake_2026_11_17` with a `requires_admission` link from the intake hub OWE-7999 (the review of 2026-11-17 moved them off OWE-3000, whose intake read only dag/derivations at main 59a70538). The same review set status_detail DISCHARGED_PROOF_OBLIGATION on OWE-3387, OWE-3388, OWE-3389, OWE-4546, OWE-4547 and OWE-4548, inside the range closed above, because DER-10002 and DER-10007 through DER-10012 now prove them. A DERIVED node also lists `S0_lean_core_host` and a `requires_admission` link from OWE-01. That admission link is not a spine placement. A node that names a Lean file also has `lean_module`, `receipt_json`, non-empty `lean_theorems`, and a matching `lean_inventory` entry. Every theorem in the new module is named by some node. Every new module has a DAG node, a Lean receipt JSON, and a row in `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`. Zero unregistered modules.

Each new node gets one Rust check that fails when that node claim is wrong. One test function per node id, under `code/rust/checks/checks_g03/tests/test_snf_retirement_<milestone>.rs`. `rust_checks` entries are paths under `code/rust` ending in `.rs`. Do not point a node at an unrelated existing check.

Layers for a claim: a short passage in `atlas/documentation/claims_and_dag/atlas.md`, a ledger row, a DAG node plus a link to its anchor, a note under `dag/derivations/10_snf_retirement`, Lean when the milestone builds it, and the Rust check. Milestone work does not rewrite aggregate counters, `claim_hygiene_scope`, bucket counts, or generated audits. The audit step makes those match the JSON. `validate_derivation_dag` is an audit command, not the milestone done test, because the count fields stay stale until that step.

Receipt file, written by the milestones and not by this plan: `dag/derivations/10_snf_retirement/source_file_receipts.md`. Columns: path, sha256, commit, date read, what it claims, and the node id, or `none` with a reason. Date read is 2026-11-16. Hash and commit come from the inventory TSV and are checked against the source blob at that commit. One inventory path has one receipt row. A contract triple may share one node id. Several ids may be listed when one file supports several nodes.

Do not duplicate a claim `origin/main` already carries. Link the receipt to that node.

- `normal_forms/nf.change.rational_quotient.md`, `.svg`, and `.yaml` link to OWE-3540.
- `normal_forms/nf.change.sign_switching.md`, `.svg`, and `.yaml` link to OWE-3541.
- ExternalBqnf circulation invariance and the nonzero-circulation obstruction link to OWE-3387.
- The `(SUM,COUNT)` fibre separation and the empty-delete refusal link to OWE-3388.
- The scalar-mean histories link to OWE-3389.
- `d1_d0_cancellation` and the repair composition, identity, and `d1` preservation laws link to OWE-4546.
- The balanced defect with zero circulation that the zero potential does not cancel links to OWE-4547.
- The obstruction route to an extension, and the retained remainder without one, link to OWE-4548.
- `distinct_of_witnessed_difference` links to DER-102 when it is the same statement as `irrefl_witness_ne`. If the statements differ, allocate one id in the m9 block.

DER-47, DER-55, DER-155, DER-192, and TFQ-0546 are neighbours. Do not receipt a simplex contract as if one of those nodes stated it. OWE-4368 is a different file and is not this Lean package.

Id blocks, disjoint, checked empty on 2026-11-16:

| Milestone | Block |
| --- | --- |
| m1 | OWE-7000 through OWE-7049 |
| m2 | OWE-7050 through OWE-7099 |
| m3 | OWE-7100 through OWE-7199 |
| m4 | OWE-7200 through OWE-7299 |
| m5 | OWE-7300 through OWE-7599 |
| m6 | OWE-7600 through OWE-7649 |
| m7 | OWE-7650 through OWE-7699 |
| m8 | OWE-7700 through OWE-7749 |
| m9 | DER-10000 through DER-10049 when the port builds and the axiom report is clean; otherwise OWE-7800 through OWE-7849 and no Lean module |
| m10 | DER-10050 through DER-10059 when the same bar is met; otherwise OWE-7850 through OWE-7869 |
| m11 | no new id |
| m12 | no new id |

Known source obligations already tied to a contract file, to be created in that milestone unless a scan finds the same statement on `origin/main`:

- m1, eleven OPEN records in `dag/derivations/corpus/01-classical/nodes.json`: `obl.1nf.set_semantics_and_domain_admissibility`, `obl.2nf.partial_dependency_elimination`, `obl.3nf.zaniolo_membership`, `obl.4nf.fagin_multivalued_dependency_theorem`, `obl.5nf.fagin_project_join_theorem`, `obl.6nf.trivial_jd_characterization`, `obl.bcnf.functional_dependency_superkey_condition`, `obl.dknf.fagin_ultimate_normal_form`, `obl.eknf.subsumption_of_3nf`, `obl.etnf.between_4nf_and_5nf`, `obl.nf2.nest_unnest_algebraic_isomorphism`.
- m2: `obl.narnf.boxed_law_two`. Read the other epistemic contracts. Add an id in the m2 block only when the yaml pins a concrete obligation the corpus does not already name.
- m3: the fifteen OPEN records in `05-derivation/nodes.json` and the eight OPEN records in `05-measure/nodes.json` (`obl.aonf.*`, `obl.apnf.*`, `obl.obnf.*`, `obl.pdnf.*`, `obl.rpnf.*`, `obl.scnf.*`, `obl.sernf.split_retraction_identity`).
- m4: no OPEN corpus record cites only a physics contract. Read each physics yaml. Add an id in the m4 block only for a concrete obligation. The three `src.physics.*` rows are wording notes: receipt `none` with that reason, unless the yaml itself pins an obligation.
- m5: the OPEN records whose contract path is not classical, epistemic, derivation, or physics. That set is `obl.gbqnf.stokes_nilpotence_identity`, `obl.gbqnf.coboundary_repair_soundness`, `obl.mssn.bqnf.nilpotence`, `obl.mssn.bqnf.exactness_solvability`, `obl.mssn.bqnf.receipt_unverified_firewall`, `obl.eqnf.claim_hygiene_invariant`, `obl.efnf.permission_soundness_precondition`, `obl.efnf.typed_commutation_square`, `obl.sql_totality.semantic_nf4_nf5_nf6`, `obl.tsnf.boundary_nilpotence_identity`, `obl.tsnf.euler_poincare_invariance`, `obl.ascnf.sheaf_gluing_exactness`, `obl.bssnf.holonomy_soundness`, `obl.micnf.involution_cancellation_soundness`, `obl.mssn.split_extension_retraction`, `obl.mssn.rent_rule_diagonal_avoidance`, `obl.mssn.syntactic_firewall_soundness`, `obl.mssn.radical_void_container_refusal`, `obl.henf.exterior_authority_soundness`, `obl.lrbnf.finite_locality_bound`, `obl.zfnf.zero_float_optimality`, `obl.nf.experimental.7nf`, `obl.wdnf.support_size_floor`, `obl.pfnf.base_retraction_invariance`, `obl.bridge.lossless_relvar_encoding`, plus index records `bqnf.obligation.boundary_exactness` and `bqnf.obligation.boundary_repair_soundness` (contract `nf.change.bqnf`). Rational-quotient and sign-switching files link to OWE-3540 and OWE-3541 and do not take a new id.

## m1 Classical relational contracts

Theme: data-at-rest relational contracts, the `nf.classical` family (fourteen contract ids, each as markdown, diagram, and yaml).

Expected new node ids: OWE-7000 onward inside OWE-7000 through OWE-7049, one OWED node per OPEN obligation listed for m1, in corpus order. The two `src.classical.*` rows are wording notes: receipt `none` with that reason. No link to an existing simplex node is expected.

Expected Lean modules: none. The source atlas says this slice does not add a classical formalization.

Done test: `cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_snf_retirement_m1 -- --test-threads=1`. The test has one function per new id and fails when the receipt hash or the obligation text does not match the source yaml. `source_file_receipts.md` has one row for each path below.

Files: 42.

- `normal_forms/nf.classical.0nf.md`
- `normal_forms/nf.classical.0nf.svg`
- `normal_forms/nf.classical.0nf.yaml`
- `normal_forms/nf.classical.1nf.md`
- `normal_forms/nf.classical.1nf.svg`
- `normal_forms/nf.classical.1nf.yaml`
- `normal_forms/nf.classical.2nf.md`
- `normal_forms/nf.classical.2nf.svg`
- `normal_forms/nf.classical.2nf.yaml`
- `normal_forms/nf.classical.3nf.md`
- `normal_forms/nf.classical.3nf.svg`
- `normal_forms/nf.classical.3nf.yaml`
- `normal_forms/nf.classical.4nf.md`
- `normal_forms/nf.classical.4nf.svg`
- `normal_forms/nf.classical.4nf.yaml`
- `normal_forms/nf.classical.5nf.md`
- `normal_forms/nf.classical.5nf.svg`
- `normal_forms/nf.classical.5nf.yaml`
- `normal_forms/nf.classical.6nf.md`
- `normal_forms/nf.classical.6nf.svg`
- `normal_forms/nf.classical.6nf.yaml`
- `normal_forms/nf.classical.bcnf.md`
- `normal_forms/nf.classical.bcnf.svg`
- `normal_forms/nf.classical.bcnf.yaml`
- `normal_forms/nf.classical.dknf.md`
- `normal_forms/nf.classical.dknf.svg`
- `normal_forms/nf.classical.dknf.yaml`
- `normal_forms/nf.classical.eknf.md`
- `normal_forms/nf.classical.eknf.svg`
- `normal_forms/nf.classical.eknf.yaml`
- `normal_forms/nf.classical.etnf.md`
- `normal_forms/nf.classical.etnf.svg`
- `normal_forms/nf.classical.etnf.yaml`
- `normal_forms/nf.classical.nf2.md`
- `normal_forms/nf.classical.nf2.svg`
- `normal_forms/nf.classical.nf2.yaml`
- `normal_forms/nf.classical.rfnf.md`
- `normal_forms/nf.classical.rfnf.svg`
- `normal_forms/nf.classical.rfnf.yaml`
- `normal_forms/nf.classical.sknf.md`
- `normal_forms/nf.classical.sknf.svg`
- `normal_forms/nf.classical.sknf.yaml`

## m2 Epistemic observation contracts

Theme: observer, authority, freshness, and related epistemic contracts (`nf.epistemic`).

Expected new node ids: OWE-7050 onward inside OWE-7050 through OWE-7099. `obl.narnf.boxed_law_two` is the corpus obligation. Further ids only for a yaml obligation the corpus missed. `src.observation.certified_does_not_authorize` and `src.observation.freshness_poset_not_declared` are wording notes on files in this milestone: receipt `none` with that reason unless the sentence is the obligation itself.

Expected Lean modules: none.

Done test: `cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_snf_retirement_m2 -- --test-threads=1`, with one function per new id, plus a receipt row for each path below.

Files: 42.

- `normal_forms/nf.epistemic.authority.md`
- `normal_forms/nf.epistemic.authority.svg`
- `normal_forms/nf.epistemic.authority.yaml`
- `normal_forms/nf.epistemic.cnf.md`
- `normal_forms/nf.epistemic.cnf.svg`
- `normal_forms/nf.epistemic.cnf.yaml`
- `normal_forms/nf.epistemic.efnf.md`
- `normal_forms/nf.epistemic.efnf.svg`
- `normal_forms/nf.epistemic.efnf.yaml`
- `normal_forms/nf.epistemic.enf.md`
- `normal_forms/nf.epistemic.enf.svg`
- `normal_forms/nf.epistemic.enf.yaml`
- `normal_forms/nf.epistemic.freshness.md`
- `normal_forms/nf.epistemic.freshness.svg`
- `normal_forms/nf.epistemic.freshness.yaml`
- `normal_forms/nf.epistemic.location.md`
- `normal_forms/nf.epistemic.location.svg`
- `normal_forms/nf.epistemic.location.yaml`
- `normal_forms/nf.epistemic.nar_nf.md`
- `normal_forms/nf.epistemic.nar_nf.svg`
- `normal_forms/nf.epistemic.nar_nf.yaml`
- `normal_forms/nf.epistemic.observer.md`
- `normal_forms/nf.epistemic.observer.svg`
- `normal_forms/nf.epistemic.observer.yaml`
- `normal_forms/nf.epistemic.odnf.md`
- `normal_forms/nf.epistemic.odnf.svg`
- `normal_forms/nf.epistemic.odnf.yaml`
- `normal_forms/nf.epistemic.onf.md`
- `normal_forms/nf.epistemic.onf.svg`
- `normal_forms/nf.epistemic.onf.yaml`
- `normal_forms/nf.epistemic.pvnf.md`
- `normal_forms/nf.epistemic.pvnf.svg`
- `normal_forms/nf.epistemic.pvnf.yaml`
- `normal_forms/nf.epistemic.replica.md`
- `normal_forms/nf.epistemic.replica.svg`
- `normal_forms/nf.epistemic.replica.yaml`
- `normal_forms/nf.epistemic.snnf.md`
- `normal_forms/nf.epistemic.snnf.svg`
- `normal_forms/nf.epistemic.snnf.yaml`
- `normal_forms/nf.epistemic.state.md`
- `normal_forms/nf.epistemic.state.svg`
- `normal_forms/nf.epistemic.state.yaml`

## m3 Derivation contracts

Theme: derivation-family contracts (`nf.derivation`), including the measure obligations whose contract file is in this family.

Expected new node ids: OWE-7100 onward inside OWE-7100 through OWE-7199, one OWED node for each of the twenty-three OPEN derivation and measure obligations listed above. `src.derivation.plan_01_wdp_obnf` and `src.derivation.plan_02_subsumption` cite paths outside this inventory: the corpus receipt in m8 records `none` with that reason. Do not invent nodes for them here.

Expected Lean modules: none.

Done test: `cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_snf_retirement_m3 -- --test-threads=1`, with one function per new id, plus a receipt row for each path below.

Files: 30.

- `normal_forms/nf.derivation.aonf.md`
- `normal_forms/nf.derivation.aonf.svg`
- `normal_forms/nf.derivation.aonf.yaml`
- `normal_forms/nf.derivation.apnf.md`
- `normal_forms/nf.derivation.apnf.svg`
- `normal_forms/nf.derivation.apnf.yaml`
- `normal_forms/nf.derivation.ignf.md`
- `normal_forms/nf.derivation.ignf.svg`
- `normal_forms/nf.derivation.ignf.yaml`
- `normal_forms/nf.derivation.irnf.md`
- `normal_forms/nf.derivation.irnf.svg`
- `normal_forms/nf.derivation.irnf.yaml`
- `normal_forms/nf.derivation.lsnf.md`
- `normal_forms/nf.derivation.lsnf.svg`
- `normal_forms/nf.derivation.lsnf.yaml`
- `normal_forms/nf.derivation.obnf.md`
- `normal_forms/nf.derivation.obnf.svg`
- `normal_forms/nf.derivation.obnf.yaml`
- `normal_forms/nf.derivation.pdnf.md`
- `normal_forms/nf.derivation.pdnf.svg`
- `normal_forms/nf.derivation.pdnf.yaml`
- `normal_forms/nf.derivation.rpnf.md`
- `normal_forms/nf.derivation.rpnf.svg`
- `normal_forms/nf.derivation.rpnf.yaml`
- `normal_forms/nf.derivation.scnf.md`
- `normal_forms/nf.derivation.scnf.svg`
- `normal_forms/nf.derivation.scnf.yaml`
- `normal_forms/nf.derivation.sernf.md`
- `normal_forms/nf.derivation.sernf.svg`
- `normal_forms/nf.derivation.sernf.yaml`

## m4 Physics substrate contracts

Theme: physics-family contracts (`nf.physics`), including the CDT, Regge, fermion-sign, and constraint contracts.

Expected new node ids: OWE-7200 onward inside OWE-7200 through OWE-7299, and only where a yaml pins a concrete obligation that `origin/main` does not already state. Spine band `B-PHYS`. The three `src.physics.*` rows stay `none` with a wording reason unless the test fails because the yaml does pin an obligation.

Expected Lean modules: none.

Done test: `cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_snf_retirement_m4 -- --test-threads=1`. If the milestone adds no node, the test still checks that all 63 receipt rows exist and that no physics path was given a new id without a concrete obligation. The test fails if a receipt hash drifts.

Files: 63.

- `normal_forms/nf.physics.bianchi_regge.md`
- `normal_forms/nf.physics.bianchi_regge.svg`
- `normal_forms/nf.physics.bianchi_regge.yaml`
- `normal_forms/nf.physics.bqnf_fsign.md`
- `normal_forms/nf.physics.bqnf_fsign.svg`
- `normal_forms/nf.physics.bqnf_fsign.yaml`
- `normal_forms/nf.physics.bqnf_regge.md`
- `normal_forms/nf.physics.bqnf_regge.svg`
- `normal_forms/nf.physics.bqnf_regge.yaml`
- `normal_forms/nf.physics.cdt_fermion_sign.md`
- `normal_forms/nf.physics.cdt_fermion_sign.svg`
- `normal_forms/nf.physics.cdt_fermion_sign.yaml`
- `normal_forms/nf.physics.cdt_kd_doubling.md`
- `normal_forms/nf.physics.cdt_kd_doubling.svg`
- `normal_forms/nf.physics.cdt_kd_doubling.yaml`
- `normal_forms/nf.physics.cdt_matter_coupling.md`
- `normal_forms/nf.physics.cdt_matter_coupling.svg`
- `normal_forms/nf.physics.cdt_matter_coupling.yaml`
- `normal_forms/nf.physics.cdt_overlap_fermions.md`
- `normal_forms/nf.physics.cdt_overlap_fermions.svg`
- `normal_forms/nf.physics.cdt_overlap_fermions.yaml`
- `normal_forms/nf.physics.cdt_spectral_dimension.md`
- `normal_forms/nf.physics.cdt_spectral_dimension.svg`
- `normal_forms/nf.physics.cdt_spectral_dimension.yaml`
- `normal_forms/nf.physics.cdt_susy_witten.md`
- `normal_forms/nf.physics.cdt_susy_witten.svg`
- `normal_forms/nf.physics.cdt_susy_witten.yaml`
- `normal_forms/nf.physics.cdt_topological_charge.md`
- `normal_forms/nf.physics.cdt_topological_charge.svg`
- `normal_forms/nf.physics.cdt_topological_charge.yaml`
- `normal_forms/nf.physics.cdt_wick_mc.md`
- `normal_forms/nf.physics.cdt_wick_mc.svg`
- `normal_forms/nf.physics.cdt_wick_mc.yaml`
- `normal_forms/nf.physics.cdt_zolotarev_overlap.md`
- `normal_forms/nf.physics.cdt_zolotarev_overlap.svg`
- `normal_forms/nf.physics.cdt_zolotarev_overlap.yaml`
- `normal_forms/nf.physics.dfnf.md`
- `normal_forms/nf.physics.dfnf.svg`
- `normal_forms/nf.physics.dfnf.yaml`
- `normal_forms/nf.physics.l1_constraint_closure.md`
- `normal_forms/nf.physics.l1_constraint_closure.svg`
- `normal_forms/nf.physics.l1_constraint_closure.yaml`
- `normal_forms/nf.physics.lorentzian_cdt.md`
- `normal_forms/nf.physics.lorentzian_cdt.svg`
- `normal_forms/nf.physics.lorentzian_cdt.yaml`
- `normal_forms/nf.physics.pachner_lp_scaling.md`
- `normal_forms/nf.physics.pachner_lp_scaling.svg`
- `normal_forms/nf.physics.pachner_lp_scaling.yaml`
- `normal_forms/nf.physics.pwnf.md`
- `normal_forms/nf.physics.pwnf.svg`
- `normal_forms/nf.physics.pwnf.yaml`
- `normal_forms/nf.physics.rcnf.md`
- `normal_forms/nf.physics.rcnf.svg`
- `normal_forms/nf.physics.rcnf.yaml`
- `normal_forms/nf.physics.rpcnf.md`
- `normal_forms/nf.physics.rpcnf.svg`
- `normal_forms/nf.physics.rpcnf.yaml`
- `normal_forms/nf.physics.schlafli_nf.md`
- `normal_forms/nf.physics.schlafli_nf.svg`
- `normal_forms/nf.physics.schlafli_nf.yaml`
- `normal_forms/nf.physics.wdwnf.md`
- `normal_forms/nf.physics.wdwnf.svg`
- `normal_forms/nf.physics.wdwnf.yaml`

## m5 Remaining contract families

Theme: every other `nf.<family>.<form>` triple. Families in this milestone: ai, bridge, change, cochain, coda, cohomology, compilation, ddc, evidence, experimental, fsp, logic, motion, mssn, the family whose name is on the claim-hygiene list (receipt the path, do not put that word in a title), operational, pfp, query, recursion, relativistic, representation, runtime, security, and wdp.

Expected new node ids: OWE-7300 onward inside OWE-7300 through OWE-7599, one OWED node per OPEN obligation listed for m5, in the order given above. Link, and do not restate, OWE-3540 and OWE-3541. Spine band `B-INTAKE`, except a cochain obligation may sit on `B-GEO` when its statement is a coboundary fact. `src.*` wording rows that mention these files are `none` with a reason on the corpus receipt, not a second node.

Expected Lean modules: none. The checked BQNF slice is m9.

Done test: `cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_snf_retirement_m5 -- --test-threads=1`, with one function per new id, plus a receipt row for each path below. The rational-quotient and sign-switching rows name OWE-3540 and OWE-3541.

Files: 159.

- `normal_forms/nf.ai.ascnf.md`
- `normal_forms/nf.ai.ascnf.svg`
- `normal_forms/nf.ai.ascnf.yaml`
- `normal_forms/nf.bridge.wir_relvar.md`
- `normal_forms/nf.bridge.wir_relvar.svg`
- `normal_forms/nf.bridge.wir_relvar.yaml`
- `normal_forms/nf.change.bqnf_fermion_sign.md`
- `normal_forms/nf.change.bqnf_fermion_sign.svg`
- `normal_forms/nf.change.bqnf_fermion_sign.yaml`
- `normal_forms/nf.change.bqnf.md`
- `normal_forms/nf.change.bqnf.svg`
- `normal_forms/nf.change.bqnf.yaml`
- `normal_forms/nf.change.rational_quotient.md`
- `normal_forms/nf.change.rational_quotient.svg`
- `normal_forms/nf.change.rational_quotient.yaml`
- `normal_forms/nf.change.sign_switching.md`
- `normal_forms/nf.change.sign_switching.svg`
- `normal_forms/nf.change.sign_switching.yaml`
- `normal_forms/nf.cochain.dhnf.md`
- `normal_forms/nf.cochain.dhnf.svg`
- `normal_forms/nf.cochain.dhnf.yaml`
- `normal_forms/nf.coda.eqnf.md`
- `normal_forms/nf.coda.eqnf.svg`
- `normal_forms/nf.coda.eqnf.yaml`
- `normal_forms/nf.coda.gbqnf.md`
- `normal_forms/nf.coda.gbqnf.svg`
- `normal_forms/nf.coda.gbqnf.yaml`
- `normal_forms/nf.coda.mur_transport.md`
- `normal_forms/nf.coda.mur_transport.svg`
- `normal_forms/nf.coda.mur_transport.yaml`
- `normal_forms/nf.coda.tsnf.md`
- `normal_forms/nf.coda.tsnf.svg`
- `normal_forms/nf.coda.tsnf.yaml`
- `normal_forms/nf.cohomology.acnf.md`
- `normal_forms/nf.cohomology.acnf.svg`
- `normal_forms/nf.cohomology.acnf.yaml`
- `normal_forms/nf.compilation.cpnf.md`
- `normal_forms/nf.compilation.cpnf.svg`
- `normal_forms/nf.compilation.cpnf.yaml`
- `normal_forms/nf.ddc.context_boundary.md`
- `normal_forms/nf.ddc.context_boundary.svg`
- `normal_forms/nf.ddc.context_boundary.yaml`
- `normal_forms/nf.ddc.dual_witness.md`
- `normal_forms/nf.ddc.dual_witness.svg`
- `normal_forms/nf.ddc.dual_witness.yaml`
- `normal_forms/nf.ddc.hodge_canonical.md`
- `normal_forms/nf.ddc.hodge_canonical.svg`
- `normal_forms/nf.ddc.hodge_canonical.yaml`
- `normal_forms/nf.ddc.lift_ledger.md`
- `normal_forms/nf.ddc.lift_ledger.svg`
- `normal_forms/nf.ddc.lift_ledger.yaml`
- `normal_forms/nf.ddc.loss_ledger.md`
- `normal_forms/nf.ddc.loss_ledger.svg`
- `normal_forms/nf.ddc.loss_ledger.yaml`
- `normal_forms/nf.ddc.refusal_receipt.md`
- `normal_forms/nf.ddc.refusal_receipt.svg`
- `normal_forms/nf.ddc.refusal_receipt.yaml`
- `normal_forms/nf.ddc.terminal_partition.md`
- `normal_forms/nf.ddc.terminal_partition.svg`
- `normal_forms/nf.ddc.terminal_partition.yaml`
- `normal_forms/nf.ddc.trace_merkle.md`
- `normal_forms/nf.ddc.trace_merkle.svg`
- `normal_forms/nf.ddc.trace_merkle.yaml`
- `normal_forms/nf.evidence.cdc.md`
- `normal_forms/nf.evidence.cdc.svg`
- `normal_forms/nf.evidence.cdc.yaml`
- `normal_forms/nf.evidence.certificate.md`
- `normal_forms/nf.evidence.certificate.svg`
- `normal_forms/nf.evidence.certificate.yaml`
- `normal_forms/nf.evidence.ddanf.md`
- `normal_forms/nf.evidence.ddanf.svg`
- `normal_forms/nf.evidence.ddanf.yaml`
- `normal_forms/nf.evidence.loss_ledger.md`
- `normal_forms/nf.evidence.loss_ledger.svg`
- `normal_forms/nf.evidence.loss_ledger.yaml`
- `normal_forms/nf.evidence.provenance.md`
- `normal_forms/nf.evidence.provenance.svg`
- `normal_forms/nf.evidence.provenance.yaml`
- `normal_forms/nf.experimental.7nf.md`
- `normal_forms/nf.experimental.7nf.svg`
- `normal_forms/nf.experimental.7nf.yaml`
- `normal_forms/nf.experimental.bell_contextuality.md`
- `normal_forms/nf.experimental.bell_contextuality.svg`
- `normal_forms/nf.experimental.bell_contextuality.yaml`
- `normal_forms/nf.experimental.gauge.md`
- `normal_forms/nf.experimental.gauge.svg`
- `normal_forms/nf.experimental.gauge.yaml`
- `normal_forms/nf.experimental.qm_classical.md`
- `normal_forms/nf.experimental.qm_classical.svg`
- `normal_forms/nf.experimental.qm_classical.yaml`
- `normal_forms/nf.experimental.quantum_observer_ontology.md`
- `normal_forms/nf.experimental.quantum_observer_ontology.svg`
- `normal_forms/nf.experimental.quantum_observer_ontology.yaml`
- `normal_forms/nf.fsp.bssnf.md`
- `normal_forms/nf.fsp.bssnf.svg`
- `normal_forms/nf.fsp.bssnf.yaml`
- `normal_forms/nf.fsp.micnf.md`
- `normal_forms/nf.fsp.micnf.svg`
- `normal_forms/nf.fsp.micnf.yaml`
- `normal_forms/nf.logic.qanf.md`
- `normal_forms/nf.logic.qanf.svg`
- `normal_forms/nf.logic.qanf.yaml`
- `normal_forms/nf.motion.flow_control.md`
- `normal_forms/nf.motion.flow_control.svg`
- `normal_forms/nf.motion.flow_control.yaml`
- `normal_forms/nf.motion.horizon_emission.md`
- `normal_forms/nf.motion.horizon_emission.svg`
- `normal_forms/nf.motion.horizon_emission.yaml`
- `normal_forms/nf.motion.locality_lrb.md`
- `normal_forms/nf.motion.locality_lrb.svg`
- `normal_forms/nf.motion.locality_lrb.yaml`
- `normal_forms/nf.mssn.bqnf.md`
- `normal_forms/nf.mssn.bqnf.svg`
- `normal_forms/nf.mssn.bqnf.yaml`
- `normal_forms/nf.mssn.mssnf.md`
- `normal_forms/nf.mssn.mssnf.svg`
- `normal_forms/nf.mssn.mssnf.yaml`
- `normal_forms/nf.ontology.ainf.md`
- `normal_forms/nf.ontology.ainf.svg`
- `normal_forms/nf.ontology.ainf.yaml`
- `normal_forms/nf.operational.schema-totality.md`
- `normal_forms/nf.operational.schema-totality.svg`
- `normal_forms/nf.operational.schema-totality.yaml`
- `normal_forms/nf.pfp.pfnf.md`
- `normal_forms/nf.pfp.pfnf.svg`
- `normal_forms/nf.pfp.pfnf.yaml`
- `normal_forms/nf.query.spja.md`
- `normal_forms/nf.query.spja.svg`
- `normal_forms/nf.query.spja.yaml`
- `normal_forms/nf.recursion.asrf.md`
- `normal_forms/nf.recursion.asrf.svg`
- `normal_forms/nf.recursion.asrf.yaml`
- `normal_forms/nf.relativistic.lightcone.md`
- `normal_forms/nf.relativistic.lightcone.svg`
- `normal_forms/nf.relativistic.lightcone.yaml`
- `normal_forms/nf.relativistic.time_sync.md`
- `normal_forms/nf.relativistic.time_sync.svg`
- `normal_forms/nf.relativistic.time_sync.yaml`
- `normal_forms/nf.representation.dbcnf.md`
- `normal_forms/nf.representation.dbcnf.svg`
- `normal_forms/nf.representation.dbcnf.yaml`
- `normal_forms/nf.representation.gnf.md`
- `normal_forms/nf.representation.gnf.svg`
- `normal_forms/nf.representation.gnf.yaml`
- `normal_forms/nf.representation.tbnf.md`
- `normal_forms/nf.representation.tbnf.svg`
- `normal_forms/nf.representation.tbnf.yaml`
- `normal_forms/nf.runtime.mtnf.md`
- `normal_forms/nf.runtime.mtnf.svg`
- `normal_forms/nf.runtime.mtnf.yaml`
- `normal_forms/nf.runtime.zfnf.md`
- `normal_forms/nf.runtime.zfnf.svg`
- `normal_forms/nf.runtime.zfnf.yaml`
- `normal_forms/nf.security.efnf.md`
- `normal_forms/nf.security.efnf.svg`
- `normal_forms/nf.security.efnf.yaml`
- `normal_forms/nf.wdp.wdnf.md`
- `normal_forms/nf.wdp.wdnf.svg`
- `normal_forms/nf.wdp.wdnf.yaml`

## m6 Normal-form package tooling

Theme: the `normal_forms` package around the contract triples: catalog, domain checkers, golden schemas, fixtures, SQL, diagrams that are not a contract triple, the tower, and the small result helpers.

Expected new node ids: OWE-7600 onward inside OWE-7600 through OWE-7649, only when a module states a concrete obligation that no m1 through m5 node states. Otherwise the receipt links to the contract node, or `none` with the reason that the file is a schema, diagram, fixture, or adapter. Do not copy `.py` sources into this repo.

Expected Lean modules: none.

Done test: `cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_snf_retirement_m6 -- --test-threads=1`. The test fails if a tooling receipt is missing, if a new id restates an m1 through m5 obligation, or if a `.py` file was added under the worktree.

Files: 96.

- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/__init__.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/_golden_nfs/__init__.py`
- `normal_forms/_golden_nfs/naming_rule.yaml`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/_golden_nfs/normal_form_contract_schema.py`
- `normal_forms/_golden_nfs/normal_form_contract_schema.yaml`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/_golden_nfs/normal_form_definitions.py`
- `normal_forms/_golden_nfs/normal_form_definitions.yaml`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/_golden_nfs/normal_form_standard_schema.py`
- `normal_forms/_golden_nfs/normal_forms_schema.sql`
- `normal_forms/_golden_nfs/standard.yaml`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/ai.py`
- `normal_forms/bqnf_boundary_quotient.svg`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/bqnf_extrema.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/bqnf_fixture_loader.py`
- `normal_forms/bqnf_generative_lead.svg`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/bqnf_repair.py`
- `normal_forms/bqnf.svg`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/bqnf/__init__.py`
- `normal_forms/bqnf/bqnf_boundary_quotient.svg`
- `normal_forms/bqnf/bqnf_fsign_contract.yaml`
- `normal_forms/bqnf/bqnf_generative_lead.svg`
- `normal_forms/bqnf/bqnf_prompt_engine.jpg`
- `normal_forms/bqnf/prompt_immune_antibody.jpg`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/catalog_inventory.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/catalog.py`
- `normal_forms/contract_catalog.md`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/contract_model.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/contract_paths.py`
- `normal_forms/data/cdc_events.json`
- `normal_forms/data/cross_domain_reconciliation.json`
- `normal_forms/data/observers.json`
- `normal_forms/data/orders_before.json`
- `normal_forms/data/transport_certificates.json`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/db_context.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/domain/__init__.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/domain/asrf.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/domain/bqnf_fsign.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/domain/bqnf_validator.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/domain/contract_validation.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/domain/contracts.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/domain/examples.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/domain/fixture_ports.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/domain/nf_domain_index.py`
- `normal_forms/domain/nf_domain_index.yaml`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/domain/quantum_forms.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/domain/reconciliation.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/domain/relational_advanced.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/domain/relational_extensions.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/domain/relational.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/domain/topology.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/domain/tower_forms.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/evaluator.py`
- `normal_forms/exhaustive_candidates.sql`
- `normal_forms/index.svg`
- `normal_forms/index.yaml`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/ir_kernel.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/ir_lowering.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/ir_subsumption.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/ir_wiring.py`
- `normal_forms/llm_turn_v1.schema.json`
- `normal_forms/loss_ledgers.md`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/migrate_contract.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/multi_hop_composition.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/nf_contract_parser.py`
- `normal_forms/nf_domain_index.yaml`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/nf_evaluator.py`
- `normal_forms/normal_forms_schema.sql`
- `normal_forms/normal-forms-000.svg`
- `normal_forms/normal-forms-2.svg`
- `normal_forms/normal-forms-3.svg`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/observer_freshness_example.py`
- `normal_forms/observer.svg`
- `normal_forms/packaged_demo_catalog.yaml`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/paid_revenue_example.py`
- `normal_forms/README.md`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/reconciliation_example.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/relational_eval.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/rop/__init__.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/rop/err.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/rop/ok.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/rop/refusal.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/rop/result.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/sales_cochain.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/schema_sql.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/schema_totality.py`
- `normal_forms/simplex-normal-forms.svg`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/sn_dispatch.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/sn_forms.py`
- `normal_forms/standard.svg`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/tower/__init__.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/tower/golden_corpus.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/tower/grammar.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/tower/parser.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/unverified_certificate_example.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/validate_v0.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/validate_v1.py`

## m7 Atlas reading record

Theme: the source atlas entry, claim ledger, change log, and the ten archive papers.

Expected new node ids: OWE-7650 onward inside OWE-7650 through OWE-7699 only when a paper states a concrete obligation that no contract milestone owns. Otherwise link the receipt to the node that owns the same obligation. The six Omega-archive headings in `preexisting/atlas.md` are not these files and stay without a node.

Expected Lean modules: none.

Done test: `cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_snf_retirement_m7 -- --test-threads=1`. The test fails if any path below lacks a receipt row, or if a new id repeats an obligation already given an id in m1 through m6.

Files: 16.

- `atlas/.gitkeep`
- `atlas/archive/.gitkeep`
- `atlas/archive/00-reading-note.md`
- `atlas/archive/01-claim-discipline-and-five-regimes.md`
- `atlas/archive/02-classical-relational-normal-forms.md`
- `atlas/archive/03-change-boundary-quotient-and-evidence.md`
- `atlas/archive/04-observation-authority-and-refusal.md`
- `atlas/archive/05-representation-compilation-and-derivation.md`
- `atlas/archive/06-simplicial-physical-and-motion-contracts.md`
- `atlas/archive/07-studio-ir-and-recorded-evidence.md`
- `atlas/archive/08-parity-across-implementations.md`
- `atlas/archive/09-contract-register.md`
- `atlas/archive/10-wiki-merged.md`
- `atlas/documentation/claims_and_dag/atlas_change_log.md`
- `atlas/documentation/claims_and_dag/atlas_claim_ledger.md`
- `atlas/documentation/claims_and_dag/atlas.md`

## m8 Source derivation corpus and BQNF records

Theme: the source derivation index, the twelve corpus slices, and the BQNF fixtures, signatures, obligation map, and receipts.

Expected new node ids: OWE-7700 onward inside OWE-7700 through OWE-7749 only for a concrete obligation that no earlier milestone owns. The index records `bqnf.obligation.boundary_exactness` and `bqnf.obligation.boundary_repair_soundness` are owned by m5. Lean records the source marks as checked are owned by m9. `bqnf.rust_exactness_checker` is owned by m10. `bqnf.simulator_replay` and `evidence.frozen_python_rust_v1` are archived comparisons that this repo does not rerun and does not import as Python: receipt `none` with that reason. `src.disagreement.bigquery_wording` is a wording note: receipt `none` with that reason. Corpus `src.*` rows that only record wording, counts, deploy notes, or paths outside this inventory are `none` with a reason on the corpus file receipt. The corpus receipt lists every node id the file indexes.

Expected Lean modules: none.

Done test: `cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_snf_retirement_m8 -- --test-threads=1`. The test fails if a corpus or receipt path lacks a row, or if this milestone allocates an id for an obligation owned by m1 through m7, m9, or m10.

Files: 22.

- `dag/derivation_dag.json`
- `dag/derivations/bqnf/counterexamples.json`
- `dag/derivations/bqnf/fixtures/cochain_cases.json`
- `dag/derivations/bqnf/fixtures/simulator_cases.json`
- `dag/derivations/bqnf/lean_signatures.json`
- `dag/derivations/bqnf/obligation_map.json`
- `dag/derivations/bqnf/receipts/frozen_python_rust_v1.json`
- `dag/derivations/bqnf/receipts/lean_build.json`
- `dag/derivations/bqnf/receipts/python_simulator.json`
- `dag/derivations/bqnf/receipts/rust_checker.json`
- `dag/derivations/corpus/01-classical/nodes.json`
- `dag/derivations/corpus/02-change/nodes.json`
- `dag/derivations/corpus/03-observation/nodes.json`
- `dag/derivations/corpus/04-evidence/nodes.json`
- `dag/derivations/corpus/05-adjunct/nodes.json`
- `dag/derivations/corpus/05-derivation/nodes.json`
- `dag/derivations/corpus/05-measure/nodes.json`
- `dag/derivations/corpus/06-representation/nodes.json`
- `dag/derivations/corpus/07-physics-cdt/nodes.json`
- `dag/derivations/corpus/08-physics-rest/nodes.json`
- `dag/derivations/corpus/09-docs/nodes.json`
- `dag/derivations/corpus/10-web-overnight/nodes.json`

## m9 Lean BQNF slice

Theme: the pinned source Lean package for the boundary-quotient slice. Reconstruct the smallest checked fragment. Do not copy the package in bulk. Do not register the source `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, or `lean4/.gitkeep` as modules. Receipt those four. The source pin is not the worktree pin.

Expected new node ids: inside DER-10000 through DER-10049 when, and only when, each theorem builds on `leanprover/lean4:v4.33.0`, `#print axioms` stays inside `propext` and `Quot.sound`, a Rust check exists, and the receipt binds the source hash. Otherwise use OWE-7800 through OWE-7849, bucket OWED, and add no Lean file. Candidates, skipping any statement already linked above: `residual_zero_of_exact`, `circulation_of_coboundary`, `nonzero_circulation_rules_out_potential`, `d1_d0_of_declared_face`, `insert_agrees_with_recomputed_group_sum`, `d1_d0_does_not_determine_group_sum`, and `distinct_of_witnessed_difference` if it is not DER-102. Spine band `B-GEO`. Anchor the admission link as in the rules. Do not edit OWE-3387, OWE-3388, OWE-3389, OWE-4546, OWE-4547, or OWE-4548.

Expected Lean modules: `atlas/ANA-005-SMPLX/000_normal_forms/lean4/SnfRetirement/BqnfSlice.lean` for the six `Atlas.Bqnf` theorems, and `atlas/ANA-005-SMPLX/000_normal_forms/lean4/SnfRetirement/ExternalBqnf.lean` only for a theorem that is not already an OWE statement above. If the axiom bar fails, modules are none.

Done test: `lake build SnfRetirement.BqnfSlice` when a module exists, then `cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module SnfRetirement.BqnfSlice --verify-receipt`, and `cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_snf_retirement_m9 -- --test-threads=1`. If no module is added, the cargo test is the done test: it fails unless every path below has a receipt and every new id is OWED with no `lean_file`.

Files: 8.

- `lean4/.gitkeep`
- `../../../fm/lean/lake-manifest.json`
- `../../../fm/lean/lakefile.toml`
- `lean4/lean-toolchain`
- `lean4/SimplexNf.lean`
- `lean4/SimplexNf/Axioms.lean`
- `lean4/SimplexNf/BqnfSlice.lean`
- `lean4/SimplexNf/ExternalBqnf.lean`

## m10 Rust and Python checkers

Theme: the source Rust cochain checker and the Python replay adapter. Receipt the Python. Do not add it to the worktree and do not run it.

Expected new node ids: one node for `bqnf.rust_exactness_checker`, DER-10050 if the m9 port is DERIVED and this check meets the same bar, otherwise OWE-7850. The finite fixtures are the shared cases named in the source atlas: zero defect, nonzero exact defect, unfilled cycle weights 1, 1, 1, filled triangle weights 1, 0, 0, and a disconnected exact graph. `code/python/replay_bqnf.py` is `none` with the reason that the simulator replay is archived and this repo does not import Python. Empty `.gitkeep` files are `none` with the reason that they hold no claim. `Cargo.toml` and `Cargo.lock` are `none` with the reason that they are package metadata.

Expected Lean modules: none. The check cites the m9 module when that module exists.

Done test: `cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_snf_retirement_m10 -- --test-threads=1`. The test fails when the finite checker accepts a nonzero circulation as exact, or when a Python file from this inventory has been copied into the worktree.

Files: 10.

- `code/python/.gitkeep`
- `code/python/replay_bqnf.py`
- `code/python/tests/.gitkeep`
- `code/rust/.gitkeep`
- `code/rust/Cargo.lock`
- `code/rust/Cargo.toml`
- `code/rust/lib.rs`
- `code/rust/tests/.gitkeep`
- `code/rust/tests/bqnf_checker.rs`
- `code/rust/tests/dag.rs`

## m11 Test suite

Theme: the source tests. They are witnesses of claims owned by earlier milestones, not a second set of claims.

Expected new node ids: none. Each receipt links to the node whose claim the test exercises, or `none` with a reason when the test is smoke, import wiring, or a forum check with no obligation in m1 through m10.

Expected Lean modules: none.

Done test: `cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_snf_retirement_m11 -- --test-threads=1`. The test fails if any path below lacks a receipt row, if a new id was allocated, or if a `.py` test was copied into the worktree.

Files: 13.

- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_ai_rag_mcp_pipeline.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_import_flow.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_ir_kernel.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_ir_lowering.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_ir_subsumption.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_ir_wiring.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_lowering_scalar_semantics.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_multi_hop_composition.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_normal_forms.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_quantile_boundaries.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_relational_properties.py`
- `tests/test_research_forum.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/tests/test_streaming_correctness.py`

## m12 Root files and scripts

Theme: receipts only. Repository entry files and smoke scripts. No claim coding.

Expected new node ids: none. Every receipt is `none` with a reason: entry document, license, ignore rule, CI wiring, package metadata, or smoke script. Do not copy `scripts/http_smoke.py` or `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/scripts/installed_smoke.py` into the worktree.

Expected Lean modules: none.

Done test: `cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_snf_retirement_m12 -- --test-threads=1`. The test fails if any path below lacks a `none` receipt, or if this milestone adds a DAG node, a Lean file, or a ledger claim row.

Files: 10.

- `.gitattributes`
- `.github/workflows/ci.yml`
- `.gitignore`
- `IMPORT_GUIDE.md`
- `LICENSE`
- `pyproject.toml`
- `README.md`
- `scripts/browser_smoke.cjs`
- `scripts/http_smoke.py`
- `../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/scripts/installed_smoke.py`

## Assignment check

Each of the 511 inventory paths appears in exactly one milestone. Counts: m1 42, m2 42, m3 30, m4 63, m5 159, m6 96, m7 16, m8 22, m9 8, m10 10, m11 13, m12 10.
