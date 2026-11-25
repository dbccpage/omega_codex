# prose bundle for atlas/archive/080_simplex_normal_forms_source/atlas

Part 1. Unique sources: 14.

## `atlas/archive/080_simplex_normal_forms_source/atlas/atlas.md`

- original: `atlas/archive/080_simplex_normal_forms_source/atlas/atlas.md`
- sha256: `6c4bfb2fb7debce3b5ef45a1a99513a3a4dc66a19cdf61e296e44f70488cacaa`
- words: 1099

```markdown
# Simplex Normal Forms Atlas

Reader entry for the corpus and for the first checked slice. The ten papers in [`archive/`](archive/00-reading-note.md) stay the reading notes. This page says which claims are proved, which are tested, and which remain the contract's own open obligations.

**AuthorityEffect: None.** `certified_implies_authorized: false`.

## How a row is judged

Four fields stay separate.

| Field | Where it lives |
| --- | --- |
| Contract declared status | `contract.declared_status` on an obligation node. For `nf.change.bqnf` that status is `theorem_shaped`, and `verification_status` is `absent`. |
| Lean proof status | `lean_proof_status`. `elaborated` means `lake build` of `lean4/` succeeded and the cited theorem is in the sources. |
| Proof-to-claim correspondence | `claim_correspondence`. `AUTHOR_MATCHED` means this pass wrote the statement against the theorem. It is not an independent review. |
| Replay result | The receipt named by `replay_receipt`. A pass for the vendored Lean file is not a pass for the 249-case fixture. |

An archive citation may support provenance. It is not a `depends_on` edge. A contract may map to several claims. Mapping does not discharge the obligation. The machine checks are `cargo test --test dag` in `code/rust`: unique ids, resolved dependencies, acyclicity, ledger agreement, and a cited theorem or test together with its receipt.

## Layout

| Path | Role |
| --- | --- |
| [`atlas/atlas.md`](atlas.md) | This entry. |
| [`atlas/atlas_claim_ledger.md`](atlas_claim_ledger.md) | One row per claim or obligation. |
| [`atlas/atlas_change_log.md`](atlas_change_log.md) | Dated shifts in scope, evidence, or status. |
| [`atlas/archive/`](archive/00-reading-note.md) | The ten reading papers. |
| [`atlas/archive/09-contract-register.md`](archive/09-contract-register.md) | Register of the 112 contract ids. |
| [`normal_forms/`](../normal_forms/README.md) | YAML contracts. The BQNF file is [`normal_forms/nf.change.bqnf.yaml`](../normal_forms/nf.change.bqnf.yaml). |
| [`dag/derivation_dag.json`](../dag/derivation_dag.json) | BQNF slice, edges, and the list of corpus files. |
| [`dag/derivations/corpus/`](../dag/derivations/corpus/01-classical/nodes.json) | Corpus obligations and prose records. The checker composes these files with the index. |
| [`dag/derivations/bqnf/`](../dag/derivations/bqnf/obligation_map.json) | Obligation map, fixtures, counterexamples, Lean signatures, and receipts. |
| [`lean4/`](../lean4/SimplexNf.lean) | Pinned Lake package, Lean 4.35.0. |
| [`code/rust/`](../code/rust/src/lib.rs) | Exact integer checker. |
| [`code/python/replay_bqnf.py`](../code/python/replay_bqnf.py) | Replay adapter for the existing simulator. |

## Five regimes

The regimes are the ones named in [`wiki/Home.md`](../wiki/Home.md). `identity.family` is a contract field and is not the same partition. Short names collide, so the id is the key. Both `nf.physics.lorentzian_cdt` and `nf.relativistic.lightcone` use the short name `LCNF`.

### 1. Data at rest

Classical relational forms. Eleven contracts set `qualifies_as_true_normal_form`. The reading is [paper 02](archive/02-classical-relational-normal-forms.md). The register is [paper 09](archive/09-contract-register.md). This slice does not add a classical proof.

### 2. Data in motion

Boundary-Quotient Normal Form, `nf.change.bqnf`. The quotient story and the studio bound are [paper 03](archive/03-change-boundary-quotient-and-evidence.md). The contract lives at `normal_forms/nf.change.bqnf.yaml` and declares:

- `bqnf.boundary_exactness` (section 6.1), tracked as [`bqnf.obligation.boundary_exactness`](atlas_claim_ledger.md), status `OPEN`
- `bqnf.boundary_repair_soundness` (section 6.2), tracked as [`bqnf.obligation.boundary_repair_soundness`](atlas_claim_ledger.md), status `OPEN`

The developer skill's phrase "BigQuery Normal Form" is [`src.disagreement.bigquery_wording`](atlas_claim_ledger.md). It is not this contract.

The checked slice under this regime is the residual, the circulation obstruction, declared-face nilpotence, the separate grouped integer SUM, the Rust checker, and the Python simulator replay. Those rows do not close the two obligations.

### 3. Data in representation

CODA-MUR, representation, transport, and compilation. The reading is [paper 05](archive/05-representation-compilation-and-derivation.md). No representation transport theorem is in this DAG.

### 4. Data under observation

Epistemic, authority, and evidence contracts, including the refusal and loss-ledger layer that paper 03 keeps apart from the quotient. The reading is [paper 04](archive/04-observation-authority-and-refusal.md). Certification still does not authorize.

### 5. Simplicial, cochain, and physical substrate

Topology, physics, runtime, and derivation contracts. The reading is [paper 06](archive/06-simplicial-physical-and-motion-contracts.md). The vendored Lean file covers witnessed difference, `d₁d₀ = 0`, repair laws, circulation, a scalar-mean example, SUM/COUNT examples, and route examples. Each group is its own claim. Build and axiom results are the receipt [`lean_build.json`](../dag/derivations/bqnf/receipts/lean_build.json), which replays the vendored bytes. The file header still says elaboration was not observed in the original edit.

## First BQNF slice

Lean, in `Atlas.Bqnf`:

- `residual_zero_of_exact`: ω = d₀α leaves residual zero on every edge.
- `circulation_of_coboundary` and `nonzero_circulation_rules_out_potential`: a 3-cycle with nonzero circulation admits no such potential.
- `d1_d0_of_declared_face`: where the face edges chain, d₁d₀ = 0.
- `insert_agrees_with_recomputed_group_sum`: appending one integer row agrees with recomputing that group's SUM. Its assumptions are the list recursor. It does not depend on d₁d₀.

Rust returns a potential that `verify_potential` checks edge by edge, or a cycle whose signed sum is nonzero. Each step identifies an edge and its traversal direction, so parallel edges and loops can carry distinct evidence. The shared fixtures are a zero defect, a nonzero exact defect, an unfilled cycle with weights 1, 1, 1, a filled triangle with weights 1, 0, 0, and a disconnected exact graph. Each component's representative potential is pinned at 0 on its root; the disconnected test checks that the second component still accepts one added constant.

Python calls `web.app.simulate_bqnf_stream` with `use_cochain=False` and compares `total_sales` and `sale_count` with an independent recomputation. A delete with a missing or unmatched before-image does not change that state. Those tests are [`bqnf.simulator_replay`](atlas_claim_ledger.md). They are not the cochain receipt.

## Evidence that stays unreplayed

[`evidence.frozen_python_rust_v1`](atlas_claim_ledger.md) is the anomalon fixture `python_normal_forms_v1.json` at commit `703dd6de38ecd1b244f19811f2957f781538e687`. SHA-256 `18167a50d5cdea8cd24c0c7c09c88e4e6e7865baec2ff241d1b02592aed7ebfc`, 191004 bytes, freeze id `python-pfp-normal-forms-and-finite-dpo-v1`. The 249 cases are 177 relational, 8 relational_raw, 26 dpo, 16 bqnf, 12 micnf, and 10 tsnf. The fixture's `source_commit` prefix `eb5b7d675` resolves to `eb5b7d675e20b23a0af0f374d9f37e7f92078e75`. Tests `every_captured_case_matches` and `empty_payloads_are_refused_not_dropped` were not run for this record.

Pins for the other external files used by the archive are in the [reading note](archive/00-reading-note.md).

## Corpus obligations and recorded evidence

The checked fragment remains the BQNF slice above. Declared obligations and prose records live in [`dag/derivations/corpus/`](../dag/derivations/corpus/01-classical/nodes.json). `code/rust/tests/dag.rs` composes those files with the index. Papers 02 through 08 carry the addenda. Corpus nodes omit an empty `depends_on` list. The two edges already in the index are unchanged.

Sixty `proof_obligations` entries are [`OPEN`](atlas_claim_ledger.md). The contract's own `verification_status` stays on the node. An `executable` label leaves the atlas row open. Contracts whose `proof_obligations` list is empty or absent have no invented row. `bqnf.boundary_exactness` and `bqnf.boundary_repair_soundness` were already `bqnf.obligation.boundary_exactness` and `bqnf.obligation.boundary_repair_soundness`.

Forty-two prose records are `PROSE_ONLY`. They pin wording, the 2026-11-02 status counts, deployment receipts, studio routes, and the overnight log. This pass did not replay those runs. `src.docs.deploy_https_2026_11_02` is the public HTTP receipt. `src.overnight.log_claims` is GitHub Actions run `42168133446` as `overnight/LOG.md` states it. `src.observation.certified_does_not_authorize` is the hygiene wall.

`wiki/Home.md` regime 5 links `nf.physics.schlafli_regge`, `nf.physics.wdw`, and `nf.physics.page_wootters`. The contract files are `nf.physics.schlafli_nf`, `nf.physics.wdwnf`, and `nf.physics.pwnf`. That mismatch is `src.wiki.home_name_mismatches`. The same Home directory labels the eleven true normal forms as Extended Form. `src.wiki.project_status_agrees_or_not` records that `wiki/Project-Status.md` and `docs/PROJECT_STATUS.md` agree on 24 active, 87 draft, 1 deprecated, and on 35 executable, 75 absent, 2 missing.

```

## `atlas/archive/080_simplex_normal_forms_source/atlas/atlas_change_log.md`

- original: `atlas/archive/080_simplex_normal_forms_source/atlas/atlas_change_log.md`
- sha256: `f4ab704abc3eed58bbce007526ced44135a886f7cf3d78557df993b5a84d2f50`
- words: 346

```markdown
# Atlas change log

Dated shifts in scope, evidence, or status. AuthorityEffect on each entry is None.

## 2026-11-15

- Added the reader Atlas, this change log, and the claim ledger. The ledger has one row per node of `dag/derivation_dag.json`.
- Kept the ten papers in `atlas/archive/`. Corrected the BQNF contract path in paper 03 to `normal_forms/nf.change.bqnf.yaml`.
- Recorded contract obligations `bqnf.boundary_exactness` and `bqnf.boundary_repair_soundness` as `OPEN`. Their declared status remains `theorem_shaped`, and the contract `verification_status` remains `absent`. The Lean slice and the simulator replay do not discharge them.
- Recorded the developer skill's "BigQuery Normal Form" sentence as `src.disagreement.bigquery_wording`, separate from the contract definition.
- Pinned external evidence to anomalon `703dd6de38ecd1b244f19811f2957f781538e687`. The 249-case fixture is `evidence.frozen_python_rust_v1`: 191004 bytes, SHA-256 `18167a50d5cdea8cd24c0c7c09c88e4e6e7865baec2ff241d1b02592aed7ebfc`, kinds 177 relational, 8 relational_raw, 26 dpo, 16 bqnf, 12 micnf, 10 tsnf. Its `source_commit` field `eb5b7d675` resolves to `eb5b7d675e20b23a0af0f374d9f37e7f92078e75`. Status `ARCHIVED_UNREPLAYED`.
- Separated `bqnf.simulator_replay` (`TESTED_PYTHON`, receipt `python_simulator.json`) from that frozen comparison.
- Inventoried the vendored Lean declarations beyond `d1_d0_cancellation`: repair laws, circulation, a scalar-mean insufficiency example, SUM/COUNT examples, and route examples. `lake build` of those bytes passed on Lean 4.35.0. The copied header still says elaboration was not observed in the original edit.
- Added the first implementation slice: residual zero, circulation obstruction, declared-face `d₁d₀ = 0`, and a separate grouped integer SUM theorem in Lean; five exact fixtures in Rust; simulator recomputation and a missing-before-image refusal in Python.
- `bqnf.sum_update_agrees_with_recompute` has no dependency on `bqnf.d1_d0` or on any `ext.bqnf` node.
- Entered the corpus rows from `docs/`, `wiki/`, `web/`, `normal_forms/`, and `overnight/`. Sixty are `OPEN` declarations of `proof_obligations`. The prose records are `PROSE_ONLY`. The two BQNF obligations already in the DAG were not repeated. This material was not replayed, and it does not discharge an obligation.
- Kept those rows in `dag/derivations/corpus/` and left the BQNF slice in `derivation_dag.json`. The checker composes the files. Dropped the duplicated intake copies. The three repeated Home name rows are the one record `src.wiki.home_name_mismatches`.
- Appended those readings to papers 02 through 08. Home regime 5 names `nf.physics.schlafli_regge`, `nf.physics.wdw`, and `nf.physics.page_wootters`. The files are `nf.physics.schlafli_nf`, `nf.physics.wdwnf`, and `nf.physics.pwnf`.

```

## `atlas/archive/080_simplex_normal_forms_source/atlas/atlas_claim_ledger.md`

- original: `atlas/archive/080_simplex_normal_forms_source/atlas/atlas_claim_ledger.md`
- sha256: `5eb46b8f6ecd174c1392bbdf44b411ae1c240bc3205ff82393d5ead4d4602082`
- words: 3221

```markdown
# Claim ledger

One row per composed claim. The index is [`dag/derivation_dag.json`](../dag/derivation_dag.json). Corpus rows are the files in its `corpus_nodes` list. `code/rust/tests/dag.rs` checks that every composed id appears here with the same status.

`PROVED_LEAN` means the named theorem elaborated. It does not by itself mean an independent reader has matched the prose to the theorem type. That match is `AUTHOR_MATCHED` in the DAG. Contract `verification_status: absent` stays on the obligation rows. Replay results stay in the receipts.

AuthorityEffect: None. `certified_implies_authorized: false`.

| ID | Status | Statement |
| --- | --- | --- |
| bqnf.repair_residual_zero | `PROVED_LEAN` | A supplied potential with ω = d₀α leaves the repair residual zero on every edge. |
| bqnf.circulation_of_coboundary | `PROVED_LEAN` | Circulation of d₀α on the oriented 3-cycle a→b→c→a is zero. |
| bqnf.nonzero_circulation_obstruction | `PROVED_LEAN` | Nonzero circulation on that 3-cycle rules out a potential with zero residual on every edge. |
| bqnf.d1_d0 | `PROVED_LEAN` | On a face whose edges chain head to tail, d₁(d₀α) = 0. |
| bqnf.sum_update_agrees_with_recompute | `PROVED_LEAN` | Appending one integer (region, amount) row changes that region's groupSum by amount. The proof does not use d₀ or d₁. |
| bqnf.d1_d0_does_not_determine_group_sum | `PROVED_LEAN` | For the same face and potential, the North sales lists with amounts 0 and 1 give distinct group sums. |
| bqnf.rust_exactness_checker | `TESTED_RUST` | The five shared fixtures return a checkable potential or a cycle with a verifiable nonzero sum, including a disconnected graph. |
| bqnf.simulator_replay | `ARCHIVED_UNREPLAYED` | The sales/region/SUM simulator replay was recorded against web.app. That module is no longer in this tree, and the replay was not run again. |
| bqnf.obligation.boundary_exactness | `OPEN` | Contract obligation `bqnf.boundary_exactness`, section 6.1, declared `theorem_shaped`, verification absent. |
| bqnf.obligation.boundary_repair_soundness | `OPEN` | Contract obligation `bqnf.boundary_repair_soundness`, section 6.2, declared `theorem_shaped`, verification absent. |
| src.disagreement.bigquery_wording | `PROSE_ONLY` | The developer skill's "BigQuery Normal Form" wording disagrees with the contract name and is not a proof dependency. |
| evidence.frozen_python_rust_v1 | `ARCHIVED_UNREPLAYED` | Frozen 249-case Python-to-Rust fixture, SHA-256 `18167a50d5cdea8cd24c0c7c09c88e4e6e7865baec2ff241d1b02592aed7ebfc`. Not replayed here. |
| ext.bqnf.witnessed_difference | `PROVED_LEAN` | An irreflexive witnessed relation separates its endpoints. |
| ext.bqnf.d1_d0_cancellation | `PROVED_LEAN` | Vendored `d1_d0_cancellation`: d₁(d₀ f) = 0 on a triangle. |
| ext.bqnf.repair_laws | `PROVED_LEAN` | Vendored repair composition, identity, preservation of d₁, and vanishing of an exact repair. |
| ext.bqnf.circulation_obstruction | `PROVED_LEAN` | Vendored circulation of a coboundary is zero, is invariant under repair, and blocks an exact repair when nonzero. |
| ext.bqnf.scalar_mean_insufficiency | `PROVED_LEAN` | Two histories share a scalar mean and diverge after the same insertion, so the mean and the inserted value do not determine the update. |
| ext.bqnf.sum_count_examples | `PROVED_LEAN` | Concrete (sum, count) states separate the histories and match the stated insert, update, delete, and empty-delete results. |
| ext.bqnf.route_examples | `PROVED_LEAN` | Vendored routing examples, including a balanced 1, −1, 0 defect that has zero circulation and is not cancelled by the zero potential. |
| obl.1nf.set_semantics_and_domain_admissibility | `OPEN` | The contract nf.classical.1nf declares this obligation 1nf.set_semantics_and_domain_admissibility with status theorem_shaped. A 1NF relvar is a set of tuples over the declared scalar domains, with identity given by a candidate key. Domain scalarity is the schema's operator declaration. |
| obl.2nf.partial_dependency_elimination | `OPEN` | The contract nf.classical.2nf declares this obligation 2nf.partial_dependency_elimination with status theorem_shaped. Membership is first normal form plus the absence of a non-prime attribute that depends on a proper subset of a candidate key. The Heath split on that dependency is lossless. |
| obl.3nf.zaniolo_membership | `OPEN` | The contract nf.classical.3nf declares this obligation 3nf.zaniolo_membership with status theorem_shaped. Under functional dependencies, Codd's transitive-dependence condition and Zaniolo's superkey-or-prime condition define the same schemas. The Lean checker is_3nf_compliant implements the second condition on a caller-supplied list of non-trivial dependencies. |
| obl.4nf.fagin_multivalued_dependency_theorem | `OPEN` | The contract nf.classical.4nf declares this obligation 4nf.fagin_multivalued_dependency_theorem with status theorem_shaped. Every non-trivial multivalued dependency has a superkey determinant. The Fagin split on a violating multivalued dependency is lossless. |
| obl.5nf.fagin_project_join_theorem | `OPEN` | The contract nf.classical.5nf declares this obligation 5nf.fagin_project_join_theorem with status theorem_shaped. Fifth normal form means every non-trivial join dependency implied by the constraints is logically implied by the candidate keys. The superkey component screen defines SKNF and is strictly weaker than 5NF. Constraints that are not join dependencies remain the subject of domain-key normal form. |
| obl.6nf.trivial_jd_characterization | `OPEN` | The contract nf.classical.6nf declares this obligation 6nf.trivial_jd_characterization with status theorem_shaped. A relvar is in sixth normal form when every join dependency it satisfies is trivial. |
| obl.bcnf.functional_dependency_superkey_condition | `OPEN` | The contract nf.classical.bcnf declares this obligation bcnf.functional_dependency_superkey_condition with status theorem_shaped. Every non-trivial functional dependency has a superkey determinant. The Lean theorem bcnf_implies_3nf shows that a list passing the Boyce-Codd checker also passes the third-normal-form checker. Dependency preservation across a decomposition is a separate obligation and can fail. |
| obl.dknf.fagin_ultimate_normal_form | `OPEN` | The contract nf.classical.dknf declares this obligation dknf.fagin_ultimate_normal_form with status theorem_shaped. Fagin's theorem: a schema in which every constraint follows from domains and keys has no insertion or deletion anomaly expressible by those constraints. Membership for an arbitrary constraint language is not a decision procedure. The source table's enclosure phrase names this consequence relation, not an algorithm that always produces the form. |
| obl.eknf.subsumption_of_3nf | `OPEN` | The contract nf.classical.eknf declares this obligation eknf.subsumption_of_3nf with status theorem_shaped. Every relvar in EKNF is in 3NF, and every relvar in BCNF is in EKNF |
| obl.etnf.between_4nf_and_5nf | `OPEN` | The contract nf.classical.etnf declares this obligation etnf.between_4nf_and_5nf with status theorem_shaped. For functional and join dependencies, essential tuple normal form holds exactly when every implied non-trivial join dependency has at least one superkey component. Fifth normal form implies this form, and this form implies fourth normal form. Both inclusions are strict in the literature. This tree does not prove those inclusions. |
| obl.nf2.nest_unnest_algebraic_isomorphism | `OPEN` | The contract nf.classical.nf2 declares this obligation nf2.nest_unnest_algebraic_isomorphism with status theorem_shaped. On partitioned normal form, nest and unnest are inverse. Outside that class, unnest need not be inverted by nest. |
| src.classical.etnf_inclusion_verb | `PROSE_ONLY` | normal_forms/nf.classical.etnf.md embeds obligation etnf.between_4nf_and_5nf ending with this tree does not support those inclusions. normal_forms/nf.classical.etnf.yaml ends the same obligation with this tree does not prove those inclusions. The two sources disagree on that verb. Neither sentence discharges the obligation. |
| src.classical.wiki_native_implemented | `PROSE_ONLY` | Ten wiki deep-dives set Evidential Grade to NATIVE IMPLEMENTED and say the form was Verified in a tests/normal_forms Python file: test_tranche3_advanced_relational_nfs.py for 0nf, 1nf, 2nf, 3nf, 6nf, bcnf, dknf, and eknf; test_relational_confluence_and_4nf_mvd.py for 4nf; test_pjnf_5nf_join_dependency_chase.py for 5nf; and test_normal_forms.py as a second cite on 1nf. Those paths are not in this checkout. YAML verification_status is executable for nf.classical.0nf, nf.classical.3nf, and nf.classical.6nf, and absent for nf.classical.1nf, nf.classical.2nf, nf.classical.4nf, nf.classical.5nf, nf.classical.bcnf, nf.classical.dknf, and nf.classical.eknf. The wiki grade is not the contract verification_status. |
| obl.gbqnf.stokes_nilpotence_identity | `OPEN` | The contract declares obligation gbqnf.stokes_nilpotence_identity with status upstream_theorem. Atlas status stays OPEN. |
| obl.gbqnf.coboundary_repair_soundness | `OPEN` | The contract declares obligation gbqnf.coboundary_repair_soundness. An exact defect (omega = d0 alpha) preserves target state invariants under incremental repair. |
| obl.mssn.bqnf.nilpotence | `OPEN` | The contract declares obligation mssn.bqnf.nilpotence at section 13.3 (the explicitly declared triangle face), status theorem_shaped. |
| obl.mssn.bqnf.exactness_solvability | `OPEN` | The contract declares obligation mssn.bqnf.exactness_solvability at section 13 (finite examples; general exact-solver obligations remain separate). |
| obl.mssn.bqnf.receipt_unverified_firewall | `OPEN` | The contract declares obligation mssn.bqnf.receipt_unverified_firewall at section Source and wire boundaries, status theorem_shaped. |
| src.change.wiki_nonclaim_wording | `PROSE_ONLY` | Wiki canonical YAML blocks rewrite five non-claim or withdrawal sentences relative to the contract files. |
| src.change.bqnf_example_complexity | `PROSE_ONLY` | The BQNF wiki worked example places omega = d0(alpha) in Q1 and states an O(1) scan-free repair that the contract does not state. |
| src.change.mssn_treatise_subject | `PROSE_ONLY` | The MSSN-BQNF wiki deep-dive describes CDC view maintenance, not the pinned K0 cycle-repair contract. |
| src.change.cdc_treatise_subject | `PROSE_ONLY` | The CDC wiki deep-dive describes in-motion stream compaction, not the at-rest CDCEF contract. |
| obl.eqnf.claim_hygiene_invariant | `OPEN` | Contract nf.coda.eqnf declares proof obligation eqnf.claim_hygiene_invariant, status declared_upstream, ref AGENTS.md, section Claim Hygiene Rule. The declaration is not a discharge. |
| obl.narnf.boxed_law_two | `OPEN` | Contract nf.epistemic.nar_nf declares proof obligation narnf.boxed_law_two, status upstream_theorem, ref 002_s_n, section sn.md. The declaration is not a discharge. |
| src.observation.certified_does_not_authorize | `PROSE_ONLY` | Observer-Relative-Ontology and the contracts state certified_implies_authorized false. Certification does not authorize. |
| src.observation.eqnf_sources_disagree | `PROSE_ONLY` | The observer guide's kernel and KernelViolationRefusal account of nf.coda.eqnf disagrees with the contract's claim-hygiene terminals. |
| src.observation.freshness_poset_not_declared | `PROSE_ONLY` | The observer guide's AuthorizedFresh monotonicity law is not a declared obligation of nf.epistemic.freshness. |
| obl.efnf.permission_soundness_precondition | `OPEN` | Contract nf.security.efnf declares efnf.permission_soundness_precondition with status open_proof_obligation and no statement field. |
| obl.efnf.typed_commutation_square | `OPEN` | Contract nf.security.efnf declares efnf.typed_commutation_square as theorem_shaped. The commutation square is not proved here. |
| obl.sql_totality.semantic_nf4_nf5_nf6 | `OPEN` | Contract nf.operational.schema-totality declares sql_totality.semantic_nf4_nf5_nf6. Semantic domains, MVDs, and JDs stay open. |
| src.evidence.hodge_failure_wording | `PROSE_ONLY` | The Hodge contract says exact repair is impossible; the wiki YAML says inadmissible in this model. |
| src.evidence.lnlf_treatise_reconstruction | `PROSE_ONLY` | The lift-ledger treatise reconstructs by projection of LAMBDA; the contract reconstructs by step adjacency. |
| src.evidence.llnf_treatise_reconstruction | `PROSE_ONLY` | The loss-ledger treatise bounds an l1 ball; the contract reconstructs by concatenating the dropped tail. |
| src.evidence.tpnf_treatise_axes | `PROSE_ONLY` | The terminal-partition treatise names SUCCESS, REFUSAL, HALT, and ABORT; the contract names a 9-way predicate and four different axes. |
| src.evidence.trace_merkle_nonclaim | `PROSE_ONLY` | The trace-Merkle contract says a tape does not prove outside prose; the wiki YAML says it does not support that prose. |
| src.evidence.provenance_nonclaim | `PROSE_ONLY` | The provenance contract says it does not guarantee policy satisfaction; the wiki YAML says it does not ensure that under declared assumptions. |
| src.evidence.efnf_leak_nonclaim | `PROSE_ONLY` | The EFNF contract says commutation failure does not prove a leak; the wiki YAML says it does not support a leak. |
| src.evidence.schema_totality_status | `PROSE_ONLY` | The schema-totality wiki says theory established and verification executable; the contract omits both fields. |
| obl.aonf.two_rule_at_an_active_obstruction | `OPEN` | The contract declares obligation aonf.two_rule_at_an_active_obstruction. |
| obl.aonf.proposal_is_not_execution | `OPEN` | The contract declares obligation aonf.proposal_is_not_execution. |
| obl.aonf.extension_resolves | `OPEN` | The contract declares obligation aonf.extension_resolves. |
| obl.aonf.refusal_inert_terminal_absorbing | `OPEN` | The contract declares obligation aonf.refusal_inert_terminal_absorbing. |
| obl.aonf.station_order_is_supplied_not_derived | `OPEN` | The contract declares obligation aonf.station_order_is_supplied_not_derived. |
| obl.apnf.indist_equivalence_theorem | `OPEN` | The contract declares obligation apnf.indist_equivalence_theorem. |
| obl.apnf.minimal_countermodel_exhaustion | `OPEN` | The contract declares obligation apnf.minimal_countermodel_exhaustion. |
| obl.obnf.identification_always_collides | `OPEN` | The contract declares obligation obnf.identification_always_collides. |
| obl.obnf.collision_becomes_obstruction_under_irreflexivity | `OPEN` | The contract declares obligation obnf.collision_becomes_obstruction_under_irreflexivity. |
| obl.pdnf.irreflexivity_forces_distinctness | `OPEN` | The contract declares obligation pdnf.irreflexivity_forces_distinctness. |
| obl.pdnf.no_witness_on_subsingleton | `OPEN` | The contract declares obligation pdnf.no_witness_on_subsingleton. |
| obl.pdnf.two_element_realization_classification | `OPEN` | The contract declares obligation pdnf.two_element_realization_classification. |
| obl.pdnf.horn_axiom_lattice_classification | `OPEN` | The contract declares obligation pdnf.horn_axiom_lattice_classification. |
| obl.pdnf.morphism_class_initiality | `OPEN` | The contract declares obligation pdnf.morphism_class_initiality. |
| obl.pdnf.proof_relevant_witness_types | `OPEN` | The contract declares obligation pdnf.proof_relevant_witness_types. |
| obl.rpnf.replay_is_deterministic | `OPEN` | The contract declares obligation rpnf.replay_is_deterministic. |
| obl.rpnf.presentation_is_not_admission | `OPEN` | The contract declares obligation rpnf.presentation_is_not_admission. |
| obl.rpnf.reading_of_admission_unresolved | `OPEN` | The contract declares obligation rpnf.reading_of_admission_unresolved. |
| obl.scnf.first_separation_costs_two_items | `OPEN` | The contract declares obligation scnf.first_separation_costs_two_items. |
| obl.scnf.item_count_measure_admits_tied_minimizers | `OPEN` | The contract declares obligation scnf.item_count_measure_admits_tied_minimizers. |
| obl.scnf.lexicographic_measure_is_unique_up_to_isomorphism | `OPEN` | The contract declares obligation scnf.lexicographic_measure_is_unique_up_to_isomorphism. |
| obl.scnf.measures_are_declared_not_derived | `OPEN` | The contract declares obligation scnf.measures_are_declared_not_derived. |
| obl.sernf.split_retraction_identity | `OPEN` | The contract declares obligation sernf.split_retraction_identity. |
| obl.wdnf.support_size_floor | `OPEN` | The contract declares obligation wdnf.support_size_floor. |
| obl.pfnf.base_retraction_invariance | `OPEN` | The contract declares obligation pfnf.base_retraction_invariance. |
| obl.bridge.lossless_relvar_encoding | `OPEN` | The contract declares obligation bridge.lossless_relvar_encoding. Bridging WIR into a relvar preserves all adjacency facts and introduces zero spurious tuples. |
| src.derivation.plan_01_wdp_obnf | `PROSE_ONLY` | docs/plans/plan_01_wdp_obnf_micro_kernel.md says the WDP and OBNF witness micro-kernel is implemented and merged in PR 12 at commit db4150f, with normal_forms/ir_kernel.py and tests/test_ir_kernel.py. That implementation claim is not a proof of the open contract obligations, and this node is not a DAG dependency. |
| src.derivation.plan_02_subsumption | `PROSE_ONLY` | docs/plans/plan_02_subsumption_lattice.md says the subsumption lattice and dead-check elimination pass are implemented and merged in PR 13 at commit d0e834c, including a derivation chain from nf.derivation.apnf through nf.wdp.wdnf to nf.derivation.pdnf and a transport chain from nf.derivation.sernf. That implementation claim is not a proof of the open contract obligations, and this node is not a DAG dependency. |
| obl.tsnf.boundary_nilpotence_identity | `OPEN` | The contract nf.coda.tsnf declares obligation tsnf.boundary_nilpotence_identity with status machine_checked. Boundary of boundary vanishes identically on any oriented k-simplex |
| obl.tsnf.euler_poincare_invariance | `OPEN` | The contract nf.coda.tsnf declares obligation tsnf.euler_poincare_invariance with status open_proof_obligation. Formal proof pending integration into repo NormalFormsCore target |
| obl.ascnf.sheaf_gluing_exactness | `OPEN` | The contract nf.ai.ascnf declares obligation ascnf.sheaf_gluing_exactness with status theorem_shaped. |
| obl.bssnf.holonomy_soundness | `OPEN` | The contract nf.fsp.bssnf declares obligation bssnf.holonomy_soundness at section 4. Binary graph switching with status theorem_shaped. |
| obl.micnf.involution_cancellation_soundness | `OPEN` | The contract nf.fsp.micnf declares obligation micnf.involution_cancellation_soundness at section Meron pairing gate with status theorem_shaped. |
| obl.mssn.split_extension_retraction | `OPEN` | The contract nf.mssn.mssnf declares obligation mssn.split_extension_retraction at section 13.1 (chain-retraction obstruction) with status theorem_shaped. |
| obl.mssn.rent_rule_diagonal_avoidance | `OPEN` | The contract nf.mssn.mssnf declares obligation mssn.rent_rule_diagonal_avoidance at section 15 (repair obligations; no general diagonal-avoidance theorem claimed) with status theorem_shaped. |
| obl.mssn.syntactic_firewall_soundness | `OPEN` | The contract nf.mssn.mssnf declares obligation mssn.syntactic_firewall_soundness at section 14 (grammar recognition and its semantic limits) with status theorem_shaped. |
| obl.mssn.radical_void_container_refusal | `OPEN` | The contract nf.mssn.mssnf declares obligation mssn.radical_void_container_refusal at section 1 (input distinctions; no object-level void-generation theorem) with status theorem_shaped. |
| src.representation.plan_completion_not_contract_proof | `PROSE_ONLY` | docs/plans/plan_of_plans.md states that the four-plan NF-IR implementation was completed at dffdb87 and that PR #5 through PR #15 are committed, verified (Ran 44 tests in 31.448s — OK), merged, and synced to origin/main. docs/plans/plan_03_operadic_wiring_compiler.md states that the operadic wiring compiler was implemented and merged in PR #14 (ce90d22). docs/plans/plan_04_multi_target_lowering.md states that multi-target lowering was implemented and merged in PR #15 (dffdb87) and that one kernel spec compiles to three executable targets, including a representation_transport mode. nf.compilation.cpnf has no proof_obligations and its identity block does not set theory_status or verification_status. nf.coda.mur_transport has verification_status absent and no proof_obligations. Those plan sentences are not a discharged compilation or transport proof. |
| src.physics.bqnf_fsign_wiki_formal_statement | `PROSE_ONLY` | Wiki canonical YAML says the BQNF-FSIGN formal statement supports exact pairwise cancellation; both identical contract copies say it proves that cancellation. |
| src.physics.bqnf_regge_wiki_nonclaim | `PROSE_ONLY` | Wiki canonical YAML says the Regge form does not ensure under declared assumptions an O(1) global or horizon repair; the contract says it does not guarantee that repair. |
| src.physics.lorentzian_cdt_wiki_nonclaim | `PROSE_ONLY` | Wiki canonical YAML says Lorentzian CDT does not support de Sitter convergence; the contract says it does not prove that convergence. |
| obl.henf.exterior_authority_soundness | `OPEN` | The contract declares obligation henf.exterior_authority_soundness with status deferred. exterior authority is limited to emitted packets and declared finite lifts. This row tracks that declaration. It does not supply the proof. |
| obl.lrbnf.finite_locality_bound | `OPEN` | The contract declares obligation lrbnf.finite_locality_bound with status deferred. finite propagation bound is sound for the declared graph metric and dependency radius. This row tracks that declaration. It does not supply the proof. |
| obl.zfnf.zero_float_optimality | `OPEN` | The contract declares obligation zfnf.zero_float_optimality at section 1. The Zero-Float Law and Exact Duality with status theorem_shaped. This row tracks that declaration. It does not supply the section 1. The Zero-Float Law and Exact Duality proof. |
| obl.nf.experimental.7nf | `OPEN` | The contract nf.experimental.7nf declares an obligation with status Experimental conjecture and no id. define executable observer-separation checks before any promotion from research status. This row tracks that declaration. It does not supply the proof. |
| src.docs.catalog_counts | `PROSE_ONLY` | PROJECT_STATUS on 2026-11-02 records 112 contracts with declared counts 24 active, 87 draft, 1 deprecated; 35 executable, 75 absent, 2 missing; 48 established, 42 proposed, 11 experimental, 9 admitted, 2 missing; the counts are declarations, not audits. |
| src.docs.wiki_diagrams_not_receipts | `PROSE_ONLY` | PROJECT_STATUS says wiki diagrams and Certified Output are not execution receipts, and certification does not confer authority. |
| src.docs.correctness_scope | `PROSE_ONLY` | CORRECTNESS_SCOPE bounds the sales simulator and the SQLite lowering tests, and says those tests are not a general compiler correctness proof. |
| src.docs.deploy_https_2026_11_02 | `PROSE_ONLY` | The 2026-11-02T22:54:43Z public-live receipt records 15 passing HTTPS checks on smplxnf.anomalon.com and does not establish browser acceptance or a commit from health version 0.1.0. |
| src.docs.historical_domain_mismatch | `PROSE_ONLY` | The 2026-11-02T22:25:34Z receipt records smplxnf.anomalon.com serving smplcache-live at commit 810fc7cf0d99, passed false, and is kept as history. |
| src.docs.ci_hosted_checks | `PROSE_ONLY` | PROJECT_STATUS records hosted CI runs 41529136846 and 41537312875 as passed, including 232 premerge tests, as written and not rerun here. |
| src.docs.plans_are_plans | `PROSE_ONLY` | The five plan files are plans; on 2026-11-02 plans 1 through 4 say implemented and merged, and plan_of_plans records a 44-test run at dffdb87. |
| src.docs.research_forum_scope | `PROSE_ONLY` | The forum index calls 01 a whitepaper, and the October 2026 proceedings say deliberations are not formal mathematical proofs; AuthorityEffect is None. |
| src.docs.browser_verification_records | `PROSE_ONLY` | The 2026-11-03 live headless report passed 14 of 19 checks and failed five narrow layouts; the local final report passed 29 of 29 and is not a production success claim. |
| src.docs.distribution_bounds | `PROSE_ONLY` | DISTRIBUTION says the smoke check covers 112 contracts and that CI build checks do not establish live availability or general mathematical correctness. |
| src.docs.mvp_design_targets | `PROSE_ONLY` | MVP_SELECTION selects Option E and, on 2026-11-02, calls latency and availability sentences design targets rather than measured guarantees. |
| src.web.studio_routes | `PROSE_ONLY` | web/app.py mounts healthz, presets, four API posts, /static, /, a 308 from /studio to /studio/, and the five-tab studio. Three studio tools are labeled Experimental. overview.html is an unmounted copy of front.html. |
| src.web.api_smoke_scope | `PROSE_ONLY` | The smoke file names ten tests. Its main path does not call the three live database tests. This pass did not re-run them, and they are not the replay module. |
| src.web.authority_hygiene | `PROSE_ONLY` | Home and the studio app say AuthorityEffect None and certified_implies_authorized false. Certification does not authorize an environment. |
| src.overnight.log_claims | `PROSE_ONLY` | LOG.md names run 42168133446, 240 passed and 0 skipped, 33/33 browser checks, and the baseline and after image paths. The cited timing file is not 824 ms, and the cited baseline suite is 1 failed and 231 passed. Not replayed. |
| src.overnight.not_done | `PROSE_ONLY` | Not done says none: unit, 600 seeded, frontend, 33/33 browser, and live database checks passed in run 42168133446 with 240 passed and 0 skipped. Not replayed. |
| src.wiki.home_contract_count | `PROSE_ONLY` | Home.md says 112 contracts and says diagrams and Certified Output labels are not execution receipts. |
| src.wiki.home_name_mismatches | `PROSE_ONLY` | Regime aliases schlafli_regge, wdw, and page_wootters have no contract file. The files are schlafli_nf, wdwnf, and pwnf. Eleven true classical contracts are labeled Extended Form. Two BQNF ids are stored under normal_forms/bqnf/. |
| src.wiki.project_status_agrees_or_not | `PROSE_ONLY` | wiki/Project-Status.md and docs/PROJECT_STATUS.md agree on 24 active, 87 draft, 1 deprecated and on 35 executable, 75 absent, 2 missing. |

```

## `atlas/archive/080_simplex_normal_forms_source/atlas/archive/00-reading-note.md`

- original: `atlas/archive/080_simplex_normal_forms_source/atlas/archive/00-reading-note.md`
- sha256: `cd5f8b72f7383104476bbf76deb6ddfacc02684239a5d03492fc8923cc3a4a1d`
- words: 869

```markdown
---
series: Simplex Normal Forms Archive
date: 2026-11-15
authority_effect: None
certified_implies_authorized: false
---

# Reading note for the archive papers

This directory holds a research-style reading of the normal-form corpus. The papers do not add theorems. They record what the sources declare, where an implementation checks a declaration, and where the sources disagree. External files are pinned by repository, full commit, path, and identifier in the source table. The Atlas entry point is [`../atlas.md`](../atlas.md). The claim ledger is [`../atlas_claim_ledger.md`](../atlas_claim_ledger.md).

## Corpus counted here

A parse of every normal-form contract under `normal_forms/`, excluding `index.yaml`, `nf_domain_index.yaml`, `packaged_demo_catalog.yaml`, and the golden schema files `standard.yaml` and `normal_form_definitions.yaml`, yields **113 YAML documents** and **112 distinct `identity.id` values**. The wiki has **112** pages whose names begin with `nf.`. Those sets match once both of the following are kept in view:

- `nf.operational.schema-totality` is a contract. Its filename contains the substring `schema`, which is why a careless filter can drop it. It is included here.
- `nf.physics.bqnf_fsign` is stored twice, with the same id and the same bytes: `normal_forms/nf.physics.bqnf_fsign.yaml` and `normal_forms/bqnf/bqnf_fsign_contract.yaml`. Both say `version: v1.3`. The papers count the id once and name both files.

Declared `identity.status` on the distinct ids: {'active': 24, 'draft': 87, 'deprecated': 1}.
Declared `theory_status`: {'established': 48, 'proposed': 42, '—': 2, 'experimental': 11, 'admitted': 9}.
Declared `verification_status`: {'executable': 35, 'absent': 75, '—': 2}. A missing field is shown as an em dash. `nf.compilation.cpnf` and `nf.operational.schema-totality` are the two identity blocks that do not carry `theory_status` or `verification_status`.

These status, theory, and verification totals are the same totals `docs/PROJECT_STATUS.md` recorded on 2026-11-02 (24 active, 87 draft, 1 deprecated; 48 established, 42 proposed, 11 experimental, 9 admitted, 2 missing; 35 executable, 75 absent, 2 missing). Agreement of the counts is not an audit that every `executable` label has a passing test.

Eleven contracts set `definition.quadrilateral.qualifies_as_true_normal_form` to true: `nf.classical.1nf`, `nf.classical.2nf`, `nf.classical.3nf`, `nf.classical.4nf`, `nf.classical.5nf`, `nf.classical.6nf`, `nf.classical.bcnf`, `nf.classical.eknf`, `nf.classical.etnf`, `nf.classical.rfnf`, `nf.classical.sknf`. The other contracts are extended form contracts, or they leave the flag unset.

Family counts by `identity.family`: {'authority': 1, 'bridge': 1, 'change': 6, 'coda': 2, 'compilation': 1, 'derivation': 12, 'epistemic': 15, 'evidence': 8, 'experimental': 8, 'motion': 3, 'physics': 20, 'query': 1, 'recursion': 1, 'relativistic': 2, 'representation': 5, 'runtime': 3, 'security': 1, 'shape': 17, 'topology': 2, 'transport': 3}.

## Papers

1. [Claim discipline and the five regimes](01-claim-discipline-and-five-regimes.md)
2. [Classical relational normal forms](02-classical-relational-normal-forms.md)
3. [Change, boundary quotients, and evidence](03-change-boundary-quotient-and-evidence.md)
4. [Observation, authority, and refusal](04-observation-authority-and-refusal.md)
5. [Representation, compilation, and derivation](05-representation-compilation-and-derivation.md)
6. [Simplicial, physical, and motion contracts](06-simplicial-physical-and-motion-contracts.md)
7. [Studio, the NF-IR stack, and recorded evidence](07-studio-ir-and-recorded-evidence.md)
8. [Parity across Python, Rust, Lean, and the techne skills](08-parity-across-implementations.md)
9. [Contract register](09-contract-register.md)
10. [Wiki essays, merged](10-wiki-merged.md)

Paper 10 is one reading of the essay pages in `wiki/`. It does not replace papers 01–09, and it is not an Atlas entry.

## Sources

In-repo paths are the files in this repository. Their binding for the Atlas revision is the SHA-256 recorded on the corresponding DAG node, not a commit that contains the receipt itself. External paths are in `https://github.com/dbccpage/anomalon.git` at commit `703dd6de38ecd1b244f19811f2957f781538e687` unless the row names another SHA. The files below were clean at that commit.

| Repository | Commit | Path | Identifier |
| --- | --- | --- | --- |
| simplex-normal-forms | this tree | `wiki/`, `docs/`, `normal_forms/`, `web/`, `normal_forms/` | Census in this note: 113 YAML documents, 112 ids. Register: [paper 09](09-contract-register.md). |
| anomalon | `703dd6de38ecd1b244f19811f2957f781538e687` | `omega_engine_operads/skills/techne-code-normal-forms-developer/SKILL.md` | Wording "BigQuery Normal Form (BQNF)". Disagreement `src.disagreement.bigquery_wording`. |
| anomalon | `703dd6de38ecd1b244f19811f2957f781538e687` | `omega_engine_operads/skills/techne-code-normal-forms-reviewer/SKILL.md` | Reviewer census of 82 ids. |
| anomalon | `703dd6de38ecd1b244f19811f2957f781538e687` | `omega_engine_operads/skills/techne-code-normal-forms-tester/SKILL.md` | Tester skill. Exact `Fraction` policy. |
| anomalon | `703dd6de38ecd1b244f19811f2957f781538e687` | `lean4/research_programs/normal_forms/BQNF.lean` | Declarations inventoried in paper 06. Vendored copy SHA-256 `655384d082205acd89190bfdfffce093e7dcd41830e13b4f2a16f9f5a747790e`. |
| anomalon | `703dd6de38ecd1b244f19811f2957f781538e687` | `omega_engine_pfp/domain/bounded_contexts/mathematics/normal_forms/` | PFP modules `relational.py`, `relational_advanced.py`, `topology.py`, `quantum_forms.py`, `bqnf_validator.py`, `contracts.py`. |
| anomalon | `703dd6de38ecd1b244f19811f2957f781538e687` | `omega_engine/crates_rs/omega_solvers/src/cert_normal_forms/` | Rust checks moved from the PFP mathematics context. |
| anomalon | `703dd6de38ecd1b244f19811f2957f781538e687` | `omega_engine/crates_rs/tests/omega_solvers/normal_forms_parity.rs` | Tests `every_captured_case_matches` and `empty_payloads_are_refused_not_dropped`. Not replayed here. |
| anomalon | `703dd6de38ecd1b244f19811f2957f781538e687` | `omega_engine/crates_rs/tests/omega_solvers/fixtures/python_normal_forms_v1.json` | Freeze `python-pfp-normal-forms-and-finite-dpo-v1`. 249 cases. SHA-256 `18167a50d5cdea8cd24c0c7c09c88e4e6e7865baec2ff241d1b02592aed7ebfc`. Record `evidence.frozen_python_rust_v1`. |
| anomalon | `eb5b7d675e20b23a0af0f374d9f37e7f92078e75` | the same fixture's `source_commit` field | The field stores the prefix `eb5b7d675`, which resolves to this commit. |
| anomalon | `703dd6de38ecd1b244f19811f2957f781538e687` | `omega_engine_ppo/plans/reasoning_math/normal_forms_rust_checker.md` | Status `SPEC_ONLY`. |
| anomalon | `703dd6de38ecd1b244f19811f2957f781538e687` | `omega_engine/crates_rs/auto_p/src/compiler/sql_normal_form.rs` | `compile_sql_normal_form`, `verify_sql_normal_form`. |
| anomalon | `703dd6de38ecd1b244f19811f2957f781538e687` | `omega_engine_governance/_law/20_execution/auto_p_compiler_sql_normal_form.contract.yaml` | `urn:omega:rust:auto_p:compiler_sql_normal_form:v1.0.0`. Evidence ceiling `LocalReplay`. |
| anomalon | `703dd6de38ecd1b244f19811f2957f781538e687` | `omega_engine_ppo/architecture_review/22_normal_form_quotient_descent.md` | Open gaps `RUST-01`, `O4-01`, `O6-1`. |

The 249-case comparison and any replay against this repository's simulator are different records. The simulator replay is `bqnf.simulator_replay`.

Wiki diagrams and the phrase "Certified Output" are not execution receipts. `wiki/Home.md` and `docs/PROJECT_STATUS.md` say this explicitly. AuthorityEffect on the sources read for these papers is None.

## Obligations entered 2026-11-15

The derivation DAG index remains the BQNF slice. Declared `proof_obligations` are `OPEN` rows in `dag/derivations/corpus/`, and prose records from `docs/`, `wiki/`, `web/`, and `overnight/` are `PROSE_ONLY` rows in those same files. `code/rust/tests/dag.rs` composes the index with `corpus_nodes`. Addenda are appended to papers 02 through 08. An empty or missing `proof_obligations` list was left empty. No new `depends_on` edge was added. Public trees used as the reading pins are [docs](https://github.com/dbccpage/simplex-normal-forms/tree/main/docs) and [wiki](https://github.com/dbccpage/simplex-normal-forms/tree/main/wiki). The rows were taken from this checkout.

```

## `atlas/archive/080_simplex_normal_forms_source/atlas/archive/01-claim-discipline-and-five-regimes.md`

- original: `atlas/archive/080_simplex_normal_forms_source/atlas/archive/01-claim-discipline-and-five-regimes.md`
- sha256: `e20310560cc8a0cecbe678af3499945a865956510028911572df68bfa7c01090`
- words: 846

```markdown
---
series: Simplex Normal Forms Archive
date: 2026-11-15
authority_effect: None
certified_implies_authorized: false
---

# Claim discipline and the five regimes

## Abstract

The simplex normal-forms corpus gathers classical relational normal forms and a larger set of extended form contracts under one YAML schema, `smplx.nf.contract.v0`. The wiki home page organizes that set into five regimes: data at rest, data in motion, data in representation, data under observation, and a cochain, topological, and physical substrate. This paper states the four-pillar test the corpus uses, the claim-hygiene quadrant it repeats, and the boundary between a declared contract and an executed check.

## 1. What a page in this corpus is

`wiki/Home.md` counts 112 canonical contracts, each with a wiki treatise and an SVG. Each treatise follows a fixed shape: identity, a four-pillar table, a worked transition, terminal routes, and non-claims. The matching YAML lives under `normal_forms/`. `normal_forms/README.md` separates two grades inside that schema. A true normal form is one whose quadrilateral says `qualifies_as_true_normal_form: true` and whose reconstruction is a relational project-join fact. An extended form contract may still exclude an anomaly, name an invariant, and route a terminal, while reconstructing by a repair stream, a compilation pass, or a boundary map rather than by a natural join.

`wiki/Theory-and-Cochain-Substrate.md` writes the four pillars as anomaly exclusion, a lossless reconstruction theorem, a dependency-preservation analysis, and syntactic decidability from the declared schema rather than from one accidental table body. The reconstruction theorems it names are Heath (1971) for a binary split under a functional dependency, Fagin (1977) for a binary split under a multivalued dependency, and Rissanen (1977) for an n-ary join dependency. For discrete cochains it writes the Hodge-style split `c = d0 p + h + d1* q` over the rationals. Where a constraint family is not decidable from the heading, the same page says the evaluator should emit `BudgetUnknown` or `Unsupported` rather than guess. Domain-key normal form and quantifier-alternation normal form are the examples it gives.

## 2. The five regimes

The home page's regime table is a reading guide, not a second copy of `identity.family`.

Data at rest asks whether a stored schema eliminates a named redundancy and reconstructs losslessly. The page lists the classical chain from `nf.classical.0nf` through `nf.classical.dknf`, including BCNF, EKNF, ETNF, RFNF, SKNF, and the nested form `nf.classical.nf2`.

Data in motion asks whether an insert, update, or delete is an exact local coboundary. The page lists `nf.change.bqnf`, `nf.coda.gbqnf`, the fermion-sign instance, the rational quotient, sign switching, and `nf.evidence.cdc`. The theory page writes the quotient `Q^1 = C^1 / im(d^0)` and four routes: Preserve when the defect is zero, Repair when the defect is a coboundary, Recompute or Invalidate when the class is a closed residual, and Invalidate or ClosureFailure when the coboundary of the defect is nonzero or the before-image is missing.

Data in representation asks whether an update commutes with a change of representation up to a sealed loss. The transport law on the theory page is `D_target ∘ F = F-bar ∘ D_source ⊕ Loss(F)`. A dropped field without a loss-ledger entry routes to `LossLedgerMissing`. A transport certificate does not authorize the target (`AuthorityLaundering` routes to Refuse). The home page's name for this transport contract is `nf.coda.mur_transport`. The same page records that an older spelling of that name was retired.

Data under observation asks whether a claim is fresh, chained to a provenance, and distinguishable for a named observer. The home page lists authority, freshness, observer, `nf.coda.eqnf`, `nf.epistemic.odnf`, `nf.epistemic.nar_nf`, and `nf.ddc.terminal_partition`.

The substrate regime asks for `∂² = 0`, an orthogonal Hodge decomposition, a rational duality gap of zero, and Bianchi or Regge closure. The page points at topological simplex normal form, discrete Hodge normal form, the Hodge canonical form, zero-float rational form, the dual witness, and the Regge, Schläfli, Lorentzian CDT, Wheeler-DeWitt, and Page-Wootters contracts.

## 3. The hygiene quadrant

The home page ends with the same four-line quadrant that individual contracts repeat. It supports machine-checkable schema validation, cochain defect classification, and terminal routing across the contract set. It does not grant operational authority and does not certify an environment the model does not contain. The narrow claim is that each contract conforms to `standard.yaml`, maps local routes to canonical terminals, and keeps `certified_implies_authorized: false`. The next test it asks for is cross-contract composition along a relational-to-cochain pipeline.

`normal_forms/README.md` repeats the quadrant for the Symbol Game subset (proposal fidelity, epistemic quotient, generalized boundary quotient, compilation, token-bounded form, epistemic fibration, certificate, loss ledger, quantifier alternation, and the quantum-classical experiment). That file's front matter sets `Lean: false` among its evidence grades and dates `last_verified` at 2026-09-29. Its canonical-source pointer leaves this repository.

## 4. How to read a status field

`identity.status` is active, draft, or, for `nf.cohomology.acnf`, deprecated. `theory_status` is established, proposed, experimental, or admitted. `verification_status` is either `executable` or `absent`, except on `nf.compilation.cpnf` and `nf.operational.schema-totality`, where `theory_status` and `verification_status` are both absent from the identity block. `docs/PROJECT_STATUS.md` warns that these are declarations. A wiki diagram is not a receipt. Regex checks on claim words do not establish mathematical correctness. The full register is paper 09.

## Sources

`wiki/Home.md`. `wiki/Theory-and-Cochain-Substrate.md`. `wiki/Project-Status.md`. `normal_forms/README.md`. `normal_forms/_golden_nfs/standard.yaml`. `docs/PROJECT_STATUS.md`.

```

## `atlas/archive/080_simplex_normal_forms_source/atlas/archive/02-classical-relational-normal-forms.md`

- original: `atlas/archive/080_simplex_normal_forms_source/atlas/archive/02-classical-relational-normal-forms.md`
- sha256: `7b6aad15e3469dd2e5f585e803f99373720cea29580436a595f4c237508ddf16`
- words: 1969

```markdown
---
series: Simplex Normal Forms Archive
date: 2026-11-15
authority_effect: None
certified_implies_authorized: false
---

# Classical relational normal forms

## Abstract

The contracts whose ids begin with `nf.classical.` are the corpus's account of Codd, Boyce, Fagin, Date, and Darwen. Eleven of them are the only contracts that set `qualifies_as_true_normal_form: true`. This paper records the chain the wiki publishes, the reconstruction theorems the theory page names, and the narrow executable surface in this repository and in the Rust checker that later absorbed the Python predicates.

## 1. The chain

`wiki/Home.md` places these forms in the data-at-rest regime. The shape family in `identity.family` is wider: it also holds discrete Hodge normal form, Hodge canonical normal form, and minimal symbol system normal form. Those three are deferred to paper 06. The classical ids are these 14 contracts.

| ID | Short | Theory | Verification | Status | True NF | Excluded anomaly |
| --- | --- | --- | --- | --- | --- | --- |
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

`0NF` is the raw carrier. `1NF` requires atomic scalar domains. `2NF` excludes partial dependence on a candidate key. `3NF` excludes transitive dependence of a non-prime attribute. `EKNF` sits between 3NF and BCNF as elementary-key form. `BCNF` requires every non-trivial functional dependency to have a superkey determinant. `4NF` moves from functional dependencies to multivalued dependencies. `ETNF` and `RFNF` address tuple essentiality and key-component redundancy. `SKNF` is the restricted fifth-normal-form reading. `5NF` is project-join normal form. `6NF` is the irreducible temporal or key-plus-one-attribute form as this corpus defines it. `DKNF` is domain-key normal form, which the theory page treats as the point where unrestricted constraints leave syntactic decidability. `NF2` is the nested, non-first-normal-form carrier and is marked draft.

## 2. BCNF, in the contract's own words

`normal_forms/nf.classical.bcnf.yaml` cites Boyce and Codd, 1974, *Recent Investigations in Relational Data Base Systems*. Its formal statement: a relvar is in Boyce-Codd normal form when every non-trivial functional dependency `X -> Y` has `X` as a superkey. The lossless-join pillar names Heath 1971 and a lexicographic tie-break on the attribute tuples `(X, Y)`. The dependency-preservation pillar is `not_always`. The witness is the heading `(S, J, T)` with `SJ -> T` and `T -> J`: the Heath split into `(T, J)` and `(S, T)` is lossless and drops `SJ -> T` as a constraint local to either component. Non-claims in that file include: BCNF does not by itself preserve every functional dependency; it does not certify a runtime repair without a cochain substrate; it does not imply authorization; it is unrelated to the quarantined Bell contextuality contract.

The wiki page `normal_forms/nf.classical.bcnf.md` repeats that quadrilateral and adds the street-city-zip worked case, where `zip -> city` and `zip` is not a superkey. Its terminal map sends Accept to Preserve, RejectNonSuperkeyDeterminant to Reject, and RequireDecomposition to Decompose. Required declarations are heading, candidate keys, superkeys, functional dependencies, and the relation predicate. Required evidence is empty. `verification_status` on this contract is `absent`.

## 3. What is implemented

Inside `simplex-normal-forms`, `normal_forms/README.md` says the mathematical predicates live in `normal_forms.domain` and that the surrounding modules are filesystem, SQLite, and YAML adapters. `docs/MVP_SELECTION.md` names `normal_forms/domain/relational.py` as the Armstrong-closure and 1NF–6NF module of the data-at-rest subsystem, together with a tableau chase. The studio route `POST /api/relational/normalize` in `web/app.py` is the public face of that workbench. `docs/PROJECT_STATUS.md` limits the browser compiler: it demonstrates functional-dependency lowering and one constructed subsumption comparison. It does not compile all 112 contracts.

The later PFP domain module `omega_engine_pfp/domain/bounded_contexts/mathematics/normal_forms/relational.py` no longer computes the closure itself. Its module docstring says the checks run in the native host action `relational_normal_form_evaluate`, implemented by `omega_solvers::cert_normal_forms`. A host refusal becomes `ValueError` with the host message. A missing host raises `NativeUnavailable`. The Rust file `cert_normal_forms/relational.rs` exposes `closure`, `check_1nf`, `check_2nf`, `check_3nf`, `check_bcnf`, `minimal_cover`, `project_dependencies`, `synthesize_3nf_bernstein`, `decompose_bcnf_tree`, and `check_dependency_preservation`. `relational_advanced.py` in the same PFP package is the Bernstein synthesis and BCNF tree surface, again as a caller of that host.

`omega_engine/crates_rs/auto_p/src/compiler/sql_normal_form.rs` is a different, narrower artifact. Its header says one checked AutoP profile is lowered through PTIR to SQLite, and that proof bodies are not mathematical evidence. It embeds a copy of `nf.classical.bcnf.yaml` and exposes `compile_sql_normal_form` and `verify_sql_normal_form`. The governance file `auto_p_compiler_sql_normal_form.contract.yaml` binds those symbols, sets `authority_effect: none`, and sets `evidence_ceiling: LocalReplay`. It does not own authority promotion.

## 4. Limits

Most classical contracts declare `verification_status: absent`. The classical contracts marked `executable` in the identity block are `nf.classical.0nf`, `nf.classical.3nf`, and `nf.classical.6nf`. An `executable` label is not, by itself, the list of functions in `relational.rs`. The techne developer skill still shows a sample BCNF document with `family: classical`, `theory_status: classical`, and `verification_status: verified`. The file `normal_forms/nf.classical.bcnf.yaml` in this repository says `family: shape`, `theory_status: established`, and `verification_status: absent`. The skill sample is not the contract.

## Sources

`wiki/Home.md`. `wiki/Theory-and-Cochain-Substrate.md`. `normal_forms/nf.classical.bcnf.md`. `normal_forms/nf.classical.*.yaml`. `normal_forms/README.md`. `web/app.py`. `docs/MVP_SELECTION.md`. `docs/PROJECT_STATUS.md`. PFP `relational.py` and `relational_advanced.py`. `cert_normal_forms/relational.rs`. `auto_p/src/compiler/sql_normal_form.rs`. `auto_p_compiler_sql_normal_form.contract.yaml`. `techne-code-normal-forms-developer/SKILL.md`.

---

## Classical proof obligations entered

AuthorityEffect: None. certified_implies_authorized: false.

Each row is a contract declaration. The declaration does not discharge the obligation. Atlas status is OPEN. chain.requires and chain.implied_by are a declared chain, not a depends_on edge. No theorem is added here.

| obligation id | contract id | declared obligation status | verification_status | one-line statement |
| --- | --- | --- | --- | --- |
| 1nf.set_semantics_and_domain_admissibility | nf.classical.1nf | theorem_shaped | absent | A 1NF relvar is a set of tuples over the declared scalar domains, with identity given by a candidate key. Domain scalarity is the schema's operator declaration. |
| 2nf.partial_dependency_elimination | nf.classical.2nf | theorem_shaped | absent | Membership is first normal form plus the absence of a non-prime attribute that depends on a proper subset of a candidate key. The Heath split on that dependency is lossless. |
| 3nf.zaniolo_membership | nf.classical.3nf | theorem_shaped | executable | Under functional dependencies, Codd's transitive-dependence condition and Zaniolo's superkey-or-prime condition define the same schemas. The Lean checker is_3nf_compliant implements the second condition on a caller-supplied list of non-trivial dependencies. |
| 4nf.fagin_multivalued_dependency_theorem | nf.classical.4nf | theorem_shaped | absent | Every non-trivial multivalued dependency has a superkey determinant. The Fagin split on a violating multivalued dependency is lossless. |
| 5nf.fagin_project_join_theorem | nf.classical.5nf | theorem_shaped | absent | Fifth normal form means every non-trivial join dependency implied by the constraints is logically implied by the candidate keys. The superkey component screen defines SKNF and is strictly weaker than 5NF. Constraints that are not join dependencies remain the subject of domain-key normal form. |
| 6nf.trivial_jd_characterization | nf.classical.6nf | theorem_shaped | executable | A relvar is in sixth normal form when every join dependency it satisfies is trivial. |
| bcnf.functional_dependency_superkey_condition | nf.classical.bcnf | theorem_shaped | absent | Every non-trivial functional dependency has a superkey determinant. The Lean theorem bcnf_implies_3nf shows that a list passing the Boyce-Codd checker also passes the third-normal-form checker. Dependency preservation across a decomposition is a separate obligation and can fail. |
| dknf.fagin_ultimate_normal_form | nf.classical.dknf | theorem_shaped | absent | Fagin's theorem: a schema in which every constraint follows from domains and keys has no insertion or deletion anomaly expressible by those constraints. Membership for an arbitrary constraint language is not a decision procedure. The source table's enclosure phrase names this consequence relation, not an algorithm that always produces the form. |
| eknf.subsumption_of_3nf | nf.classical.eknf | theorem_shaped | absent | Every relvar in EKNF is in 3NF, and every relvar in BCNF is in EKNF |
| etnf.between_4nf_and_5nf | nf.classical.etnf | theorem_shaped | absent | For functional and join dependencies, essential tuple normal form holds exactly when every implied non-trivial join dependency has at least one superkey component. Fifth normal form implies this form, and this form implies fourth normal form. Both inclusions are strict in the literature. This tree does not prove those inclusions. |
| nf2.nest_unnest_algebraic_isomorphism | nf.classical.nf2 | theorem_shaped | absent | On partitioned normal form, nest and unnest are inverse. Outside that class, unnest need not be inverted by nest. |

## No declared proof obligation

- nf.classical.0nf: proof_obligations is an empty list. theory_status established, contract_status draft, verification_status executable, qualifies_as_true_normal_form false. No definition.chain.
- nf.classical.rfnf: proof_obligations key is absent. theory_status established, contract_status active, verification_status absent, qualifies_as_true_normal_form true. definition.chain keys: requires, implied_by. Not an obligation and not a depends_on edge.
- nf.classical.sknf: proof_obligations key is absent. theory_status established, contract_status active, verification_status absent, qualifies_as_true_normal_form true. definition.chain keys: requires, implied_by, strict_gap_below. Not an obligation and not a depends_on edge.

## Disagreements

- src.classical.etnf_inclusion_verb. normal_forms/nf.classical.etnf.yaml says this tree does not prove those inclusions. normal_forms/nf.classical.etnf.md embeds this tree does not support those inclusions. Same obligation id, etnf.between_4nf_and_5nf.
- src.classical.wiki_native_implemented. Deep-dive Evidential Grade NATIVE IMPLEMENTED and a Verified-in cite appear in normal_forms/nf.classical.0nf.md, normal_forms/nf.classical.1nf.md, normal_forms/nf.classical.2nf.md, normal_forms/nf.classical.3nf.md, normal_forms/nf.classical.4nf.md, normal_forms/nf.classical.5nf.md, normal_forms/nf.classical.6nf.md, normal_forms/nf.classical.bcnf.md, normal_forms/nf.classical.dknf.md, and normal_forms/nf.classical.eknf.md. The cited tests/normal_forms paths are not in this checkout. Contract verification_status is executable only for nf.classical.0nf, nf.classical.3nf, and nf.classical.6nf, and absent for the other seven.
- Embedded canonical YAML replaces a guarantee word and was not given its own node. The polarity stays negative. normal_forms/nf.classical.3nf.yaml says preservation guarantee; normal_forms/nf.classical.3nf.md says preservation ensure under declared assumptions. normal_forms/nf.classical.4nf.yaml says is not guaranteed to remain expressible; normal_forms/nf.classical.4nf.md says is not ensured under declared assumptions to remain expressible. normal_forms/nf.classical.bcnf.yaml says not guaranteed by BCNF alone; normal_forms/nf.classical.bcnf.md says not ensured under declared assumptions by BCNF alone. normal_forms/nf.classical.eknf.yaml says drops that guarantee and does not guarantee runtime repair; normal_forms/nf.classical.eknf.md says drops that ensure under declared assumptions and does not ensure under declared assumptions runtime repair. normal_forms/nf.classical.etnf.yaml says Theorem 1.13 guarantees; normal_forms/nf.classical.etnf.md says Theorem 1.13 ensures under declared assumptions. normal_forms/nf.classical.rfnf.yaml says is not guaranteed; normal_forms/nf.classical.rfnf.md says is not ensured under declared assumptions.
- The canonical YAML embed matches the contract file for normal_forms/nf.classical.0nf.yaml, normal_forms/nf.classical.1nf.yaml, normal_forms/nf.classical.2nf.yaml, normal_forms/nf.classical.5nf.yaml, normal_forms/nf.classical.6nf.yaml, normal_forms/nf.classical.dknf.yaml, normal_forms/nf.classical.nf2.yaml, and normal_forms/nf.classical.sknf.yaml, and the matching wiki page of the same stem.

AuthorityEffect: None. certified_implies_authorized: false.

```

## `atlas/archive/080_simplex_normal_forms_source/atlas/archive/03-change-boundary-quotient-and-evidence.md`

- original: `atlas/archive/080_simplex_normal_forms_source/atlas/archive/03-change-boundary-quotient-and-evidence.md`
- sha256: `339feac9c67322def560aef4febf4e947c68efe4eb09659931653e2feb568dad`
- words: 1787

```markdown
---
series: Simplex Normal Forms Archive
date: 2026-11-15
authority_effect: None
certified_implies_authorized: false
---

# Change, boundary quotients, and evidence

## Abstract

Boundary-quotient normal form is the corpus's name for incremental repair of a declared query boundary under change-data-capture events. The theory page states it as a cochain quotient. The studio implements one bounded simulator. The evidence-family contracts are the receipts, ledgers, and schema-totality profile that the repair and transport stories refer to. This paper keeps those layers separate.

## 1. The quotient

`wiki/Theory-and-Cochain-Substrate.md` defines, over an admitted boundary `∂Q`, a defect `ω` in `C^1` and the quotient `Q^1 = C^1 / im(d^0)`. Exact defects repair by a local potential. Closed residuals recompute. A failure of `d^1 ω = 0`, or a missing before-image, refuses. `docs/research_forum/README.md` uses the same quotient, written there as `Q^1 = C^1 / im(d_0)`, as the SimpleCache thesis: certified in-place repair, certified preservation when the event misses the boundary, and certified refusal with an invalidation certificate otherwise. That forum compares the pattern with cache-aside stores, full differential-dataflow maintenance, and partially evaluated dataflow proxies. The forum's prices, TCO percentages, and deployment sketches are in `01_executive_whitepaper.md` and `03_commercial_upgrades.md`. `docs/PROJECT_STATUS.md` says research-forum scenarios remain subject to their stated assumptions, and that claim-word checks do not establish correctness.

## 2. Change-family contracts

| ID | Short | Theory | Verification | Status | True NF | Excluded anomaly |
| --- | --- | --- | --- | --- | --- | --- |
| `nf.change.bqnf` | BQNF | proposed | absent | draft | no | silent under-invalidation / uncertified local repair during incremental maintenance |
| `nf.change.bqnf_fermion_sign` | BQNF-FSIGN | proposed | executable | active | — | uncertified sign cancellation or laundering exponential sign variance into gauge without an explicit involution witness |
| `nf.change.rational_quotient` | RATIONAL_QUOTIENT | proposed | executable | active | — | Different representatives of a declared equivalence class appearing as distinct normal representatives |
| `nf.change.sign_switching` | SIGN_SWITCHING | proposed | executable | active | — | Different representatives of a declared equivalence class appearing as distinct normal representatives |
| `nf.coda.gbqnf` | GBQNF | established | executable | draft | — | unclassified state drift, silent non-commuting transformations, or uncertified local patching without coboundary exactness |
| `nf.mssn.bqnf` | MSSN-BQNF | proposed | executable | draft | no | uncertified local repair / unverified coboundary lift during MSS-N level transitions and cycle repairs |

`nf.change.bqnf` is the general contract and is draft. `nf.coda.gbqnf` is the generalized form and is marked established and executable. `nf.change.rational_quotient` and `nf.change.sign_switching` are proposed sections marked executable. `nf.mssn.bqnf` ties the quotient to the minimal symbol system. `nf.change.bqnf_fermion_sign` is an instance, not the physics-family Regge or CDT series. The duplicate YAML for `nf.physics.bqnf_fsign` lives beside the BQNF fixtures under `normal_forms/bqnf/` and is counted in paper 06 because its `identity.family` is `representation`.

`normal_forms/README.md` describes GBQNF, for the Symbol Game runtime, as tracking exact, closed, and open residual classes: a defect is repairable when it is exact.

## 3. The simulator that actually runs

`docs/CORRECTNESS_SCOPE.md` bounds `POST /api/bqnf/simulate`. The model is one declared sales relation, grouped by `region`, with finite numeric `amount`, the aggregates SUM, MIN, and MAX, and an optional status predicate. Unsupported boundary shapes return HTTP 400. Only a certified, evidence-sufficient Repair mutates state. Unrelated relations and inactive predicate rows preserve state. Duplicate sales are a multiset. The simulator does not deduplicate events, store durable offsets, or replay transactions. Region deltas replay grouped totals and counts. They are not an extremum or quantile reconstruction certificate. Quantile membership uses exact half-open comparisons on stored float bounds, `lower_bound <= amount < upper_bound`, and refuses a width with no representable nondegenerate base interval. The cited tests are `tests/test_streaming_correctness.py` and `tests/test_quantile_boundaries.py`. Passing them is the scope of that file, not a general stream-complexity bound. The same file says extremum lookup complexity is not an end-to-end stream bound.

`normal_forms/README.md` places the exact predicates in the domain package and names `bqnf_repair.py`, `bqnf_extrema.py`, and the domain validator as the local machinery. The web route is `web/app.py`, `POST /api/bqnf/simulate`.

## 4. Evidence contracts

The evidence family is the receipt layer: dual witness, refusal receipt, CDC evidence, certificate, deterministic data-flow architecture, loss ledger, provenance, and the SQL totality profile.

| ID | Short | Theory | Verification | Status | True NF | Excluded anomaly |
| --- | --- | --- | --- | --- | --- | --- |
| `nf.ddc.dual_witness` | DWNF | established | executable | active | no | primal-only defect claims without dual circulation certificates, or unprincipled tie-breaking overriding primary defect worsening |
| `nf.ddc.refusal_receipt` | RRNF | established | executable | active | no | untyped failure states, unhandled execution crashes, state-mutating refusals, or unconstrained retry loops |
| `nf.evidence.cdc` | CDCEF | proposed | absent | draft | no | uncertified write events |
| `nf.evidence.certificate` | CertF | proposed | absent | draft | no | uncertified representation transport |
| `nf.evidence.ddanf` | DDANF | proposed | absent | draft | no | a trace that cannot be replayed to the same state hashes and the same defect vectors |
| `nf.evidence.loss_ledger` | LLF | proposed | absent | draft | no | unledgered erasure |
| `nf.evidence.provenance` | ProvF | proposed | absent | draft | no | unprovenanced tuple derivation |
| `nf.operational.schema-totality` | SQL-TOTAL | — | — | active | no | Null identity, vacuous coverage, duplicate or foreign candidates, and unverified reconstruction. |

`nf.operational.schema-totality` preserves the invariant that every source table has total keys and that declared-key projections are lossless, with coverage exact in set and cardinality. Its non-claims say that SQL coverage does not prove an externally supplied verifier verdict, that storage scalars do not establish semantic atomicity of JSON or CSV, that undeclared dependencies are not inferred, and that key-plus-one-attribute projections do not certify unrestricted 6NF. `normal_forms/loss_ledgers.md` is the prose companion for loss ledgers. The theory page requires a sealed loss entry, trigger `coda_mur.unmapped_field_drop`, before a field drop is admitted.

## 5. Contract obligations, and a separate wording disagreement

The contract file is [`normal_forms/nf.change.bqnf.yaml`](../../normal_forms/nf.change.bqnf.yaml), `identity.id` `nf.change.bqnf`. Its `proof_obligations` declare two theorem-shaped ids:

| Obligation | Section | Declared status | Atlas row | Atlas status |
| --- | --- | --- | --- | --- |
| `bqnf.boundary_exactness` | 6.1 | `theorem_shaped` | `bqnf.obligation.boundary_exactness` | `OPEN` |
| `bqnf.boundary_repair_soundness` | 6.2 | `theorem_shaped` | `bqnf.obligation.boundary_repair_soundness` | `OPEN` |

The contract itself has `theory_status: proposed`, `status: draft`, and `verification_status: absent`. The obligation map is [`dag/derivations/bqnf/obligation_map.json`](../../dag/derivations/bqnf/obligation_map.json). The Lean residual theorem, the Rust checker, and the simulator replay are narrower claims. They do not discharge either obligation. Their prerequisites do not include these rows, and these rows do not depend on them.

The developer skill is a different source. At anomalon `703dd6de38ecd1b244f19811f2957f781538e687`, `omega_engine_operads/skills/techne-code-normal-forms-developer/SKILL.md` expands BQNF as "BigQuery Normal Form" and describes append-only change-stream deduplication. That sentence is the source disagreement `src.disagreement.bigquery_wording`. It is not the definition in the contract, and it is not a proof dependency. `wiki/Home.md` and `wiki/Theory-and-Cochain-Substrate.md` use Boundary-Quotient Normal Form, which is the name in the YAML. The reviewer skill lists category confusion between classical relational forms and change-stream repair as a high-severity defect. The tester skill stays with the cochain side: it asks for out-of-order CDC, duplicate mutation keys, timestamp jitter, and watermark checks against the boundary-quotient repair.

## Sources

`wiki/Theory-and-Cochain-Substrate.md`. `wiki/Home.md`. [`normal_forms/nf.change.bqnf.yaml`](../../normal_forms/nf.change.bqnf.yaml), obligations `bqnf.boundary_exactness` and `bqnf.boundary_repair_soundness`. `normal_forms/nf.coda.gbqnf.yaml`. `normal_forms/nf.evidence.*.yaml`. `normal_forms/nf.ddc.dual_witness.yaml`. `normal_forms/nf.ddc.refusal_receipt.yaml`. `normal_forms/nf.operational.schema-totality.yaml`. `normal_forms/loss_ledgers.md`. `normal_forms/README.md`. `docs/CORRECTNESS_SCOPE.md`. `docs/research_forum/README.md`. `docs/PROJECT_STATUS.md`. `web/app.py`. The three techne skills, pinned in [paper 00](00-reading-note.md).

---

# Change and quotient obligations entered

AuthorityEffect: None. `certified_implies_authorized: false`.

Mapped slice claims do not discharge these obligations. A declared chain is not a `depends_on` edge. `verification_status` stays on the contract. Atlas status stays `OPEN` where the contract says `executable` or `upstream_theorem`.

| Obligation | Contract | Section | Declared status | Node | Atlas status |
| --- | --- | --- | --- | --- | --- |
| `gbqnf.stokes_nilpotence_identity` | `nf.coda.gbqnf` | `lean4/Derivation/BoundaryCancellation.lean` | `upstream_theorem` | `obl.gbqnf.stokes_nilpotence_identity` | `OPEN` |
| `gbqnf.coboundary_repair_soundness` | `nf.coda.gbqnf` | none | `upstream_theorem` | `obl.gbqnf.coboundary_repair_soundness` | `OPEN` |
| `mssn.bqnf.nilpotence` | `nf.mssn.bqnf` | `13.3 (the explicitly declared triangle face)` | `theorem_shaped` | `obl.mssn.bqnf.nilpotence` | `OPEN` |
| `mssn.bqnf.exactness_solvability` | `nf.mssn.bqnf` | `13 (finite examples; general exact-solver obligations remain separate)` | `theorem_shaped` | `obl.mssn.bqnf.exactness_solvability` | `OPEN` |
| `mssn.bqnf.receipt_unverified_firewall` | `nf.mssn.bqnf` | `Source and wire boundaries` | `theorem_shaped` | `obl.mssn.bqnf.receipt_unverified_firewall` | `OPEN` |

`gbqnf.coboundary_repair_soundness` has no section. Its contract statement, whitespace collapsed, is: An exact defect (omega = d0 alpha) preserves target state invariants under incremental repair.

`nf.coda.gbqnf` has `theory_status: established`, `contract_status: draft`, and `verification_status: executable`. `nf.mssn.bqnf` has `theory_status: proposed`, `contract_status: draft`, and `verification_status: executable`. Neither label closes the rows above. The declared refs, including `19L57G1` and `lean4/Derivation/BoundaryCancellation.lean`, are not derivation edges.

`nf.mssn.bqnf` writes nilpotence both as `d1 . d0 == 0` in the preserved invariant and as `d1 . d2 == 0` in a validation criterion. `obl.mssn.bqnf.nilpotence` does not choose between those readings and does not record a proof.

## Already in the DAG

| Obligation | Contract | Section | Declared status | Node | Atlas status |
| --- | --- | --- | --- | --- | --- |
| `bqnf.boundary_exactness` | `nf.change.bqnf` | `6.1` | `theorem_shaped` | `bqnf.obligation.boundary_exactness` | `OPEN` |
| `bqnf.boundary_repair_soundness` | `nf.change.bqnf` | `6.2` | `theorem_shaped` | `bqnf.obligation.boundary_repair_soundness` | `OPEN` |

These two stay open. This addendum does not re-emit `obl.bqnf.boundary_exactness` or `obl.bqnf.boundary_repair_soundness`. `nf.change.bqnf` has `theory_status: proposed`, `contract_status: draft`, and `verification_status: absent`. The Lean residual, the Rust checker, and the simulator replay do not discharge either obligation.

## Contracts with no obligation node

| Contract | File | proof_obligations |
| --- | --- | --- |
| `nf.change.bqnf_fermion_sign` | `normal_forms/nf.change.bqnf_fermion_sign.yaml` | key absent |
| `nf.change.rational_quotient` | `normal_forms/nf.change.rational_quotient.yaml` | key absent |
| `nf.change.sign_switching` | `normal_forms/nf.change.sign_switching.yaml` | key absent |
| `nf.evidence.cdc` | `normal_forms/nf.evidence.cdc.yaml` | empty list |

No node was invented for a missing or empty `proof_obligations` list. There is no `normal_forms/nf.change.bqnf_fermion_sign.yaml`. The fermion-sign contract is `normal_forms/nf.change.bqnf_fermion_sign.yaml`.

## Source disagreements recorded beside the obligations

These rows are `PROSE_ONLY`. They are not proof dependencies, and they do not close the open obligations above. `src.disagreement.bigquery_wording` is already in the DAG and is not re-emitted.

| Node | Atlas status | What disagrees |
| --- | --- | --- |
| `src.change.wiki_nonclaim_wording` | `PROSE_ONLY` | Wiki canonical YAML rewrites five non-claim or withdrawal sentences. |
| `src.change.bqnf_example_complexity` | `PROSE_ONLY` | The BQNF worked example states an O(1) scan-free repair and places the coboundary equality in Q1. |
| `src.change.mssn_treatise_subject` | `PROSE_ONLY` | The MSSN-BQNF deep-dive describes CDC view maintenance rather than the pinned K0 contract. |
| `src.change.cdc_treatise_subject` | `PROSE_ONLY` | The CDC deep-dive describes in-motion stream compaction rather than the at-rest evidence form. |

```

## `atlas/archive/080_simplex_normal_forms_source/atlas/archive/04-observation-authority-and-refusal.md`

- original: `atlas/archive/080_simplex_normal_forms_source/atlas/archive/04-observation-authority-and-refusal.md`
- sha256: `32a693f97c4203343d96821adf5be911d2db72cccced773c0f9ba51ec4a78373`
- words: 2445

```markdown
---
series: Simplex Normal Forms Archive
date: 2026-11-15
authority_effect: None
certified_implies_authorized: false
---

# Observation, authority, and refusal

## Abstract

A second cluster of contracts treats the reader as part of the state. Freshness, location, replica, provenance, and observer distinguishability are draft epistemic forms. A smaller set is marked executable: the epistemic quotient, the non-authoritative realization, the terminal partition, the epistemic-fibration security form, and the autopoietic self-reference refusal. All of them keep `certified_implies_authorized: false`.

## 1. The observer regime

`wiki/Home.md` asks whether a claim is fresh, provenance-chained, and distinguishable relative to observer `O_i`. `wiki/Observer-Relative-Ontology.md` is the long guide named from the home page for the table, relation, relvar, and boundary-relvar distinction, for observer-poset monotonicity, and for the governance wall. This paper does not restate that guide as a theorem. It records the contract register the YAML identity blocks actually carry.

Epistemic, authority, security, and recursion contracts:

| ID | Short | Theory | Verification | Status | True NF | Excluded anomaly |
| --- | --- | --- | --- | --- | --- | --- |
| `nf.ddc.terminal_partition` | TPNF | established | executable | active | no | post-terminal mutation, continuation past halting criteria, or conflating routing terminal verdicts with sovereign authority |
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
| `nf.recursion.asrf` | ASRF | proposed | absent | draft | no | self-certification cycles where an actor certifies an artifact it produced, collusive identity masquerading, and cycles in the evaluation call graph |
| `nf.security.efnf` | EFNF | proposed | executable | draft | no | untyped projection drift, unverified policy adapters, conflation of data time with authorization time, or treating algebraic commutation as an autonomous autho… |

`nf.coda.eqnf`, Epistemic Quotient Normal Form, is the Symbol Game's four-point hygiene quad. `normal_forms/README.md` states it as supports, does not support, narrowest claim, and next test. It excludes over-claiming. It is marked established and executable, and its family is `epistemic` even though the id sits in the `coda` name. `nf.epistemic.nar_nf` is the non-authoritative realization and is likewise established and executable. The other epistemic ids, including authority, freshness, context, location, observer, distinguishability, orchestration, provenance, replica, stripe, and state, are draft. Their verification status is `absent`.

`nf.ddc.terminal_partition` is the authority-family contract. It is active, established, and executable. It is the terminal partition, not a grant of authority. `nf.security.efnf` is the epistemic-fibration envelope. `normal_forms/README.md` calls it an envelope firewall for packet validation and dialect separation. It is proposed, draft, and marked executable. `nf.recursion.asrf` refuses autopoietic self-reference in which the caller and the verifier collapse. It is proposed and draft, with verification absent.

## 2. What the reviewer skill requires of these pages

`techne-code-normal-forms-reviewer/SKILL.md` audits contracts against `smplx.nf.contract.v0` and `standard.yaml`. The defects it names are schema mismatch, an incomplete quadrilateral, a data posture outside `at_rest`, `in_motion`, and `in_transformation`, an unmapped terminal, authorization leakage (`authorized_by` not null, or `certified_implies_authorized: true`), category confusion, claim-hygiene breach, unearned verification, and index drift. Its sample size is 82 contract ids. This repository's wiki lists 112. The skill is a review procedure for a PFP tree, not a census of this checkout. Its receipt format still asks for the four-line hygiene quadrant on every reviewed id.

The same skill forbids treating a classical relational invariant as a change-stream repair or as a physical conjecture. Observation contracts sit in a third category: they constrain what a named reader may say about a carrier. They do not decompose a relvar, and they do not repair a coboundary.

## 3. Studio surface

`docs/MVP_SELECTION.md` selects four workbenches. The fourth is the AI loss-ledger context gateway. `web/app.py` exposes it as `POST /api/ai/lossledger`. `docs/PROJECT_STATUS.md` limits that workbench to whitespace-separated tokens. It is not a model tokenizer and it does not establish semantic preservation. `normal_forms/ai.py` is the module the plan-of-plans file associates with projection and freshness decorators. Those decorators are code in this repository. They are not the epistemic YAML contracts becoming executable.

## 4. Limits

Draft epistemic contracts with `verification_status: absent` are specifications of intended terminals. The home page's narrow claim covers schema conformance and the authorization flag. It does not cover a theorem that observer posets are monotone in every implementation. The next test named on the home page remains multi-stage composition, not a single-page unit check.

## Sources

`wiki/Home.md`. `wiki/Observer-Relative-Ontology.md`. `normal_forms/nf.epistemic.*.yaml`. `normal_forms/nf.coda.eqnf.yaml`. `normal_forms/nf.ddc.terminal_partition.yaml`. `normal_forms/nf.security.efnf.yaml`. `normal_forms/nf.recursion.asrf.yaml`. `normal_forms/README.md`. `techne-code-normal-forms-reviewer/SKILL.md`. `web/app.py`. `docs/MVP_SELECTION.md`. `docs/PROJECT_STATUS.md`. `docs/plans/plan_of_plans.md`.

---

## Addendum. Declared obligations in the local epistemic checkout

AuthorityEffect: None. `certified_implies_authorized: false`.

This addendum is written to be appended to the observation paper. It records the `proof_obligations` lists actually present in `normal_forms/nf.epistemic.*.yaml` and `normal_forms/nf.coda.eqnf.yaml` on the local checkout. The public wiki pin is `https://github.com/dbccpage/simplex-normal-forms/tree/main/wiki`. Text below is from the local files, not from a network fetch. An empty list or a missing key is not an invented obligation. A declared obligation is not a discharge. `verification_status: executable` does not change the atlas status. Upstream `ref` and `section` fields are chain labels, not `depends_on` edges. `identity.contract_status` is `draft` on every row below. `identity.status` is also `draft` on every row.

### Register

| ID | Excluded anomaly | identity.status | theory_status | verification_status | proof_obligations |
| --- | --- | --- | --- | --- | --- |
| `nf.coda.eqnf` | authority laundering, ungrounded hype verbs, promotion of implementation tests to universal mathematical theorems, and arbitrary breaking of tied minimal models | draft | established | executable | `eqnf.claim_hygiene_invariant` (`declared_upstream`, ref `AGENTS.md`, section Claim Hygiene Rule) |
| `nf.epistemic.authority` | availability mistaken for truth | draft | proposed | absent | empty list |
| `nf.epistemic.cnf` | context smuggling | draft | proposed | absent | empty list |
| `nf.epistemic.efnf` | external state leakage anomaly where unrepresented metadata affects operational verdicts, and non-retractive world extensions | draft | established | absent | key absent |
| `nf.epistemic.enf` | omniscience fiction | draft | proposed | absent | empty list |
| `nf.epistemic.freshness` | timeless truth | draft | proposed | absent | empty list |
| `nf.epistemic.location` | ghost locality | draft | proposed | absent | empty list |
| `nf.epistemic.nar_nf` | shadow-authority leakage where downstream mathematical realizations R(S(n)) inject unforced structure into Genesis | draft | established | executable | `narnf.boxed_law_two` (`upstream_theorem`, ref `002_s_n`, section `sn.md`) |
| `nf.epistemic.observer` | observer overreach | draft | proposed | absent | key absent |
| `nf.epistemic.odnf` | frame-free global sameness claims | draft | proposed | absent | empty list |
| `nf.epistemic.onf` | agent laundering | draft | proposed | absent | empty list |
| `nf.epistemic.pvnf` | authority hallucination | draft | proposed | absent | empty list |
| `nf.epistemic.replica` | false sameness | draft | proposed | absent | empty list |
| `nf.epistemic.snnf` | unlocatable survivability | draft | proposed | absent | empty list |
| `nf.epistemic.state` | scalar state fiction | draft | proposed | absent | empty list |

`theory_status: established` on `nf.coda.eqnf`, `nf.epistemic.efnf`, and `nf.epistemic.nar_nf` is the identity declaration. It does not close an atlas row. The two declared obligations stay `OPEN`. `nf.epistemic.efnf` has no obligation entry to open.

### Declared obligations

`obl.eqnf.claim_hygiene_invariant` copies the `nf.coda.eqnf` entry and stays `OPEN`. `obl.narnf.boxed_law_two` copies the `nf.epistemic.nar_nf` entry and stays `OPEN`. Neither row says the upstream note was checked. `certified_implies_authorized` remains false on both contracts (`authorized_by` null).

### No declared proof obligation

These thirteen contracts have an empty `proof_obligations` list or no such key. No obligation id was invented for them.

Empty list: `nf.epistemic.authority`, `nf.epistemic.cnf`, `nf.epistemic.enf`, `nf.epistemic.freshness`, `nf.epistemic.location`, `nf.epistemic.odnf`, `nf.epistemic.onf`, `nf.epistemic.pvnf`, `nf.epistemic.replica`, `nf.epistemic.snnf`, `nf.epistemic.state`.

Key absent: `nf.epistemic.efnf`, `nf.epistemic.observer`.

### Hygiene wall

`wiki/Observer-Relative-Ontology.md` states AuthorityEffect None and `certified_implies_authorized: false`, and says Authority Normal Form and the terminal partition enforce that pair on every contract evaluation. `nf.epistemic.authority` lists the non-claim that certified does not imply authorized. Every contract in the register above sets `authorized_by: null` and `certified_implies_authorized: false`. That wall is `src.observation.certified_does_not_authorize`, status `PROSE_ONLY`. It is not a dependency of any other row.

### Source disagreements that are not obligations

`wiki/Observer-Relative-Ontology.md` describes `nf.coda.eqnf` as an observation-map kernel with terminal `KernelViolationRefusal`. The contract excludes claim-hygiene failures and routes to Accept, WeakenClaim, StripHypeVerbs, RetainTie, and Refuse. This paper's section 1 already calls EQNF the four-point hygiene quad. `README.md` names epistemic quotient kernels for EQNF. `normal_forms/nf.coda.eqnf.md` has a separate Epistemic Claim Quadrant about factor uniqueness, and its embedded YAML is not byte-identical to `normal_forms/nf.coda.eqnf.yaml`: universal versus canonical, proving versus supporting, and a rewritten hype-verb list. The embedded obligation id, status, ref, and section still match the contract. The disagreement is `src.observation.eqnf_sources_disagree`. It does not replace `obl.eqnf.claim_hygiene_invariant`.

The same guide states a freshness monotonicity law and the label AuthorizedFresh. `nf.epistemic.freshness` declares Fresh, Stale, LagExceeded, Invalidate, and Refuse, and its obligation list is empty. Section 4 of this paper already says the narrow claim does not cover a theorem that observer posets are monotone in every implementation. That disagreement is `src.observation.freshness_poset_not_declared`. AuthorizedFresh is not read as authorization.

Two further treatise drifts are recorded here and are not nodes. `normal_forms/nf.epistemic.efnf.md` rewrites the invariant word guarantees to "ensures under declared assumptions"; the contract file keeps guarantees, and no proof obligation is declared. `normal_forms/nf.epistemic.authority.md` sections 2 through 5 describe freshness bounds and the labels AuthorityValid, StaleReadRefused, UnauthorisedCertificate, and AuthorityLaundering, and they name test files that are not in this checkout. The contract terminals remain AvailableOnly, Valid, Certified, Authorized, Actionable, AuthorityLaundering, and Refuse, with `verification_status: absent` and an empty obligation list. The non-claim that certified does not imply authorized does not conflict with the wall.

`nf.ddc.terminal_partition`, `nf.security.efnf`, and `nf.recursion.asrf` stay in section 1 of this paper. This addendum does not add obligations for them.

SHA-256 pins for the files cited by these rows are the `source_anchors` in `dag/derivations/corpus/03-observation/nodes.json`.

## Evidence, refusal, and DDC obligations entered

AuthorityEffect: None. `certified_implies_authorized: false`.

This addendum is for `atlas/archive/04-observation-authority-and-refusal.md`. It records the 04-evidence intake. It does not discharge any obligation. A loss-ledger sentence or a refusal sentence is not a proof dependency. Atlas status stays OPEN where a contract declares an obligation, including when `verification_status` is `executable`. `normal_forms/nf.evidence.cdc.yaml` is not in this slice.

Public pin for the wiki pages: https://github.com/dbccpage/simplex-normal-forms/tree/main/wiki. The contract bytes are the local `normal_forms/` files.

### Obligations entered

Three declared `proof_obligations` entries are nodes. None is proved here.

- `obl.efnf.permission_soundness_precondition`. Contract `nf.security.efnf`. Declared status `open_proof_obligation`. No YAML `statement` field. The note asks for independent verification that `pi_U` implements the declared authorization policy. `theory_status` proposed, `contract_status` draft, `identity.status` draft, `verification_status` executable. Section is absent.
- `obl.efnf.typed_commutation_square`. Contract `nf.security.efnf`. Declared status `theorem_shaped`. Statement: `pi_{U, t+1} o Delta_t = Delta_{U, t} o pi_{U, t}` holds on all valid transitions under verified sound projections. Same identity statuses. Section is absent. Executable verification does not close the row.
- `obl.sql_totality.semantic_nf4_nf5_nf6`. Contract `nf.operational.schema-totality`. Declared status `open`. Statement: declare complete semantic domains, MVDs, and JDs before stronger normalization certification. `identity.status` is active. The keys `theory_status`, `contract_status`, and `verification_status` are absent. They are not filled from the wiki table.

### Contracts with empty or missing proof_obligations

No node was invented for these. `proof_obligations` is either `[]` or the key is missing.

- `nf.ddc.context_boundary`. Excludes anomaly: scope laundering and unmonitored carrier expansion where boundary dependencies are disguised as resolved defects. `status` active. `theory_status` established. `verification_status` executable. `proof_obligations` missing.
- `nf.ddc.dual_witness`. Excludes anomaly: primal-only defect claims without dual circulation certificates, or unprincipled tie-breaking overriding primary defect worsening. `status` active. `theory_status` established. `verification_status` executable. `proof_obligations` missing.
- `nf.ddc.hodge_canonical`. Excludes anomaly: unseparated cochain defects where exact coboundary tension and irreducible harmonic cycle circulation are entangled without orthogonal decomposition. `status` active. `theory_status` established. `verification_status` executable. `proof_obligations` missing. The wiki failure-mode wording disagreement is `src.evidence.hodge_failure_wording`, not an obligation.
- `nf.ddc.lift_ledger`. Excludes anomaly: unlicensed dimension expansions, broken step adjacency in multi-step descent/lift chains, or unresolved empty ledgers. `status` active. `theory_status` established. `verification_status` executable. `proof_obligations` missing. The treatise reconstruction disagreement is `src.evidence.lnlf_treatise_reconstruction`.
- `nf.ddc.loss_ledger`. Excludes anomaly: silent dimension truncation and unwitnessed degree-of-freedom loss during representation coarsening. `status` active. `theory_status` established. `verification_status` executable. `proof_obligations` missing. The treatise reconstruction disagreement is `src.evidence.llnf_treatise_reconstruction`. This id is not `nf.evidence.loss_ledger`.
- `nf.ddc.refusal_receipt`. Excludes anomaly: untyped failure states, unhandled execution crashes, state-mutating refusals, or unconstrained retry loops. `status` active. `theory_status` established. `verification_status` executable. `proof_obligations` missing.
- `nf.ddc.terminal_partition`. Excludes anomaly: post-terminal mutation, continuation past halting criteria, or conflating routing terminal verdicts with sovereign authority. `status` active. `theory_status` established. `verification_status` executable. `proof_obligations` missing. The treatise axis disagreement is `src.evidence.tpnf_treatise_axes`. Terminal partition is not a grant of authority.
- `nf.ddc.trace_merkle`. Excludes anomaly: non-reproducible, un-receipted, out-of-order, or mutated execution steps committed to trace. `status` active. `theory_status` established. `verification_status` executable. `proof_obligations` missing. The non-claim wording disagreement is `src.evidence.trace_merkle_nonclaim`.
- `nf.evidence.certificate`. Excludes anomaly: uncertified representation transport. `status` draft. `theory_status` proposed. `verification_status` absent. `proof_obligations` empty.
- `nf.evidence.ddanf`. Excludes anomaly: a trace that cannot be replayed to the same state hashes and the same defect vectors. `status` draft. `theory_status` proposed. `verification_status` absent. `proof_obligations` missing.
- `nf.evidence.loss_ledger`. Excludes anomaly: unledgered erasure. `status` draft. `theory_status` proposed. `verification_status` absent. `proof_obligations` empty.
- `nf.evidence.provenance`. Excludes anomaly: unprovenanced tuple derivation. `status` draft. `theory_status` proposed. `verification_status` absent. `proof_obligations` empty. The non-claim wording disagreement is `src.evidence.provenance_nonclaim`.

`nf.security.efnf` and `nf.operational.schema-totality` are not in this list. Each has at least one `proof_obligations` entry, entered above. Their extra wording disagreements are `src.evidence.efnf_leak_nonclaim` and `src.evidence.schema_totality_status`.

```

## `atlas/archive/080_simplex_normal_forms_source/atlas/archive/05-representation-compilation-and-derivation.md`

- original: `atlas/archive/080_simplex_normal_forms_source/atlas/archive/05-representation-compilation-and-derivation.md`
- sha256: `1fefaac15de5a417d2b7059442e55298ee746d731e960772e3e6d94d27f1dba4`
- words: 3278

```markdown
---
series: Simplex Normal Forms Archive
date: 2026-11-15
authority_effect: None
certified_implies_authorized: false
---

# Representation, compilation, and derivation

## Abstract

Between a relvar and a running repair, the corpus specifies how a value changes representation, how a term lowers through a compiler, and how an algebraic derivation records its obstruction. This paper groups those contracts by the family field on each identity block and then describes the four-layer NF-IR stack that `docs/plans/plan_of_plans.md` says was merged.

## 1. Register

Families `representation`, `compilation`, `derivation`, `coda`, `transport`, and `bridge`:

| ID | Short | Theory | Verification | Status | True NF | Excluded anomaly |
| --- | --- | --- | --- | --- | --- | --- |
| `nf.bridge.wir_relvar` | WIR-Relvar Bridge | proposed | absent | draft | — | uncontracted domain introduction, phantom carrier projection, un-witnessed attribute promotion |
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
| `nf.fsp.bssnf` | BSS-NF | proposed | absent | draft | no | a Monte Carlo sign problem that a diagonal sign gauge removes |
| `nf.fsp.micnf` | MIC-NF | proposed | absent | draft | no | an identity map presented as a sign reversal, a same-sign pairing presented as cancellation, and a pairing of the whole configuration space that erases the par… |
| `nf.physics.bqnf_fsign` | BQNF-FSIGN | experimental | executable | draft | no | uncertified sign-free claims without explicit positive determinant or sign-reversing involution witness (AM-FSP-2) |
| `nf.representation.dbcnf` | DBCNF | established | absent | draft | no | storing several rotations of one cycle as if they were different orbits, ambiguous necklace canonicalization, and conflation of periodic powers with strictly a… |
| `nf.representation.tbnf` | TBNF | proposed | absent | draft | no | a wire string that contains whitespace, a non-printable character, or a token outside the declared alphabet, and a string with two prefix readings |
| `nf.ddc.lift_ledger` | LNLF | established | executable | active | no | unlicensed dimension expansions, broken step adjacency in multi-step descent/lift chains, or unresolved empty ledgers |
| `nf.ddc.loss_ledger` | LLNF | established | executable | active | no | silent dimension truncation and unwitnessed degree-of-freedom loss during representation coarsening |
| `nf.representation.gnf` | GNF | proposed | absent | draft | no | gauge drift, unverified loss of protected authority fields under representation rewrites, semantic divergence masked by byte hashes, and unrecorded schema proj… |

`nf.coda.mur_transport` is the representation-transport contract. Paper 01 quotes its commutation square and the loss-ledger obligation. It is draft, and its verification status is absent. `nf.pfp.pfnf`, Proposal Fidelity Normal Form, is the other coda-family contract. `normal_forms/README.md` states its load-bearing conditions as a retraction identity `r ∘ u = id` on the base and a bound on defect growth. It is marked established and executable. It does not mint authority.

The representation family holds binary sign-switching, meron-involution cancellation, the fermion-sign boundary quotient (the id shared by two identical YAML files), De Bruijn cyclic form, and token-bounded form. Token-bounded form, in the contracts README, is the 38-character Symbol Game alphabet `{a..z, 0..9, <, >}`. De Bruijn cyclic form and token-bounded form are draft with verification absent. Gauge normal form is not in this family. Its id is `nf.representation.gnf` and its `identity.family` is `transport`.

`nf.compilation.cpnf` is the compilation contract. The contracts README describes it as deterministic bracket-string lowering. In the file read for this series, the identity block does not set `theory_status` or `verification_status`. The register shows those cells as an em dash. The contract should not be described as executable on the strength of neighboring files.

The derivation family is the MSS-N tower: active obstruction, constructive apartness, isomorphism gauge, integer ray, lawful skeletal filtration, obstruction relativization, primitive difference, replay provenance, separation cost, split extension-retraction, adjoint-invariant form, and witnessed difference. Six of these are marked established and executable (`aonf`, `obnf`, `pdnf`, `rpnf`, `scnf`, `sernf`), and `nf.wdp.wdnf` is as well. The others are draft with verification absent.

Transport is three contracts: the lift ledger and the loss ledger, both established and executable, and gauge normal form, which is proposed, draft, and marked `verification_status: absent`. The lift and loss ledgers are the ascent and descent books the theory page points at when a map forgets structure.

`nf.bridge.wir_relvar` is the single bridge, from WIR to a relvar. It is draft, proposed, and unverified by its own field.

## 2. The NF-IR stack as a completion record

`docs/plans/plan_of_plans.md` is marked as a historical completion record at commit `dffdb87`. It lists PR #5 through PR #15. PR #5 is the 112 YAML contracts, 112 SVGs, and 112 wiki pages. PR #12 through PR #15 are the four plans:

- `normal_forms/ir_kernel.py`, a witness micro-kernel of carrier, collapse map, and protected law.
- `normal_forms/ir_subsumption.py`, a poset of normal forms and dead-check elimination.
- `normal_forms/ir_wiring.py`, operadic wiring with sequential, parallel, and guard composition, plus Merkle loss chains.
- `normal_forms/ir_lowering.py`, a Python guard, SQLite triggers, and a counterexample fuzzer.

The file says the milestone ran 44 tests in 31.448 seconds. It points later readers to `docs/PROJECT_STATUS.md` for the web MVP. `docs/DISTRIBUTION.md` says the original NF-IR plan documents record historical design intentions, and that current boundaries are in `docs/CORRECTNESS_SCOPE.md`.

`docs/CORRECTNESS_SCOPE.md` bounds the Python and SQLite lowering that this stack feeds. Required functional-dependency fields must be present and non-null. SQLite columns use BLOB affinity so that the number `1` and the text `"1"` stay distinct, while `1`, `1.0`, and `True` compare equal. Arbitrary Python objects, custom collations, and non-finite values are outside the equivalence evidence. The cited test is `tests/test_lowering_scalar_semantics.py`. The file says a passing run is scoped executable evidence, not a general compiler-correctness proof. Generated DDL does not migrate existing databases.

`web/app.py` exposes the explorer as `POST /api/compiler/lower`. `docs/PROJECT_STATUS.md` says this endpoint does not execute an arbitrary four-layer operadic DAG.

## 3. Quotient descent, as an open review

`omega_engine_ppo/architecture_review/22_normal_form_quotient_descent.md` defines descent: an evaluator `f` descends along a canonicalizer `π` when equivalent carriers have equal images. It names three open gaps, not three proofs. `RUST-01`: `CheckedPacket::new_checked` does not bind residual, repair, or closure hashes. `O4-01`: an operad law audit checks `k == i_left + j` rather than `i_left + j - 1`. `O6-1`: a JSONL ledger readback omits recomputation of `event_id`. The note's narrow claim is that those three sites are where canonical-digest checks still need alignment. The Rust checker plan of 2026-11-10 repeats `O4-01` as still live in `omega_engine_operads/domain/operad/law_audit.py`.

## Sources

The YAML files named in the register. `normal_forms/README.md`. `docs/plans/plan_of_plans.md` and the four plan files it links. `docs/DISTRIBUTION.md`. `docs/CORRECTNESS_SCOPE.md`. `docs/PROJECT_STATUS.md`. `normal_forms/ir_kernel.py`, `ir_subsumption.py`, `ir_wiring.py`, `ir_lowering.py`. `web/app.py`. `22_normal_form_quotient_descent.md`. `normal_forms_rust_checker.md`.

---

## Derivation-family obligations entered

This addendum lists every `proof_obligations` item from the derivation contracts in this intake, plus `nf.pfp.pfnf` and `nf.bridge.wir_relvar`, which the register above already includes. Each item is entered as OPEN. A contract field `verification_status: executable` does not close the item. A plan markdown is not a proof. AuthorityEffect: None. `certified_implies_authorized: false`.

No `depends_on` edge is recorded. Where a contract lists several obligations, that sequence is declared order, not a depends_on edge. The subsumption chain in `docs/plans/plan_02_subsumption_lattice.md` is likewise not an edge.

Counts:

- `nf.derivation.aonf`: 5. `aonf.two_rule_at_an_active_obstruction`, `aonf.proposal_is_not_execution`, `aonf.extension_resolves`, `aonf.refusal_inert_terminal_absorbing`, `aonf.station_order_is_supplied_not_derived`. Declared statuses are four `upstream_theorem` items and one `declared_upstream` item. Verification status on the contract is executable. Atlas status is OPEN.
- `nf.derivation.apnf`: 2. `apnf.indist_equivalence_theorem` (`upstream_theorem`), `apnf.minimal_countermodel_exhaustion` (`finite_computation`). Verification status is absent.
- `nf.derivation.ignf`: 0. The `proof_obligations` key is absent. No obligation was invented. The orbit-stabilizer check under validation criteria stays a validation criterion.
- `nf.derivation.irnf`: 0. The `proof_obligations` key is absent. No obligation was invented.
- `nf.derivation.lsnf`: 0. The `proof_obligations` key is absent. No obligation was invented.
- `nf.derivation.obnf`: 2. `obnf.identification_always_collides`, `obnf.collision_becomes_obstruction_under_irreflexivity`. Both are declared `upstream_theorem`. Verification status is executable. Atlas status is OPEN.
- `nf.derivation.pdnf`: 6. `pdnf.irreflexivity_forces_distinctness`, `pdnf.no_witness_on_subsingleton`, `pdnf.two_element_realization_classification` are declared `upstream_theorem`. `pdnf.horn_axiom_lattice_classification`, `pdnf.morphism_class_initiality`, `pdnf.proof_relevant_witness_types` are declared `open_upstream`. The contract says it does not close those upstream open obligations. Verification status executable does not close the three `upstream_theorem` items either.
- `nf.derivation.rpnf`: 3. `rpnf.replay_is_deterministic` and `rpnf.presentation_is_not_admission` are declared `upstream_theorem`. `rpnf.reading_of_admission_unresolved` is declared `open_upstream`. Verification status is executable. Atlas status is OPEN.
- `nf.derivation.scnf`: 4. `scnf.first_separation_costs_two_items`, `scnf.item_count_measure_admits_tied_minimizers`, `scnf.lexicographic_measure_is_unique_up_to_isomorphism` are declared `upstream_theorem`. `scnf.measures_are_declared_not_derived` is declared `declared_upstream`. Verification status is executable. Atlas status is OPEN.
- `nf.derivation.sernf`: 1. `sernf.split_retraction_identity`, declared `upstream_theorem`, section `grammar/sn.ebnf`. Verification status is executable. Atlas status is OPEN.
- `nf.wdp.wdnf`: 1. `wdnf.support_size_floor`, declared `upstream_theorem`, section `levels/level_00_admitted_cut.md`. Family derivation. Verification status is executable. Atlas status is OPEN.
- `nf.ontology.ainf`: 0. `proof_obligations` is an empty list. Triangle-identity text in validation criteria and in `definition.formal_statement` was not promoted to an obligation. Theory status is proposed. Verification status is absent.
- `nf.pfp.pfnf`: 1. `pfnf.base_retraction_invariance`, declared `upstream_theorem`, section `0_how_to_play_the_symbol_game`. Family coda. Verification status is executable. Atlas status is OPEN. The archive statement that this contract does not mint authority is unchanged.
- `nf.bridge.wir_relvar`: 1. `bridge.lossless_relvar_encoding`, declared `theorem_shaped`, with the YAML statement that bridging WIR into a relvar preserves all adjacency facts and introduces zero spurious tuples. The obligation item has no section field. Family bridge. Theory status proposed. Verification status absent. Atlas status is OPEN.

Matching wiki pages restate the same obligation ids. They do not add an obligation the YAML lacks. On the bridge page, one validation criterion says the candidate key ensures under declared assumptions that there are no duplicate directed edges, while the YAML says guarantees. The obligation statement is the same in both files.

`docs/plans/plan_01_wdp_obnf_micro_kernel.md` says the witness micro-kernel is implemented and merged in PR 12 at commit db4150f. `docs/plans/plan_02_subsumption_lattice.md` says the subsumption lattice is implemented and merged in PR 13 at commit d0e834c. Both are entered as PROSE_ONLY nodes, `src.derivation.plan_01_wdp_obnf` and `src.derivation.plan_02_subsumption`. Neither is a DAG dependency, and neither discharges an obligation the contracts leave open. This agrees with the completion-record reading in section 2 of this paper: the NF-IR plans are historical design notes, not proofs.

Nothing in the requested contract list was skipped. Obligation total: 26 OPEN nodes, plus 2 PROSE_ONLY plan nodes.

# Representation, compilation, and transport obligations entered

Addendum for `atlas/archive/05-representation-compilation-and-derivation.md`. This file is intake text. It is not appended to that paper. The derivation DAG is not updated.

AuthorityEffect: None. `certified_implies_authorized: false`. The transport law and the loss ledger are not authorization.

Local checkout is the source. Public pins for the surrounding trees are `https://github.com/dbccpage/simplex-normal-forms/tree/main/docs` and `https://github.com/dbccpage/simplex-normal-forms/tree/main/wiki`. Anchors are SHA-256 of the local files. HEAD at hash time was `074992a24e1c22a8cf50537004eaa2f4524bc308`. The hashed sources were clean in that tree.

## Obligations entered

Nine `proof_obligations` entries become nine nodes. Atlas status is `OPEN` on every one of them. `depends_on` is empty. A declared status of `machine_checked`, and a contract `verification_status` of `executable`, do not discharge the row. No Lean theorem, Rust test, or Python test is cited.

| Node | Contract | Declared status | Section |
| --- | --- | --- | --- |
| obl.tsnf.boundary_nilpotence_identity | nf.coda.tsnf | machine_checked | null |
| obl.tsnf.euler_poincare_invariance | nf.coda.tsnf | open_proof_obligation | null |
| obl.ascnf.sheaf_gluing_exactness | nf.ai.ascnf | theorem_shaped | null |
| obl.bssnf.holonomy_soundness | nf.fsp.bssnf | theorem_shaped | 4. Binary graph switching |
| obl.micnf.involution_cancellation_soundness | nf.fsp.micnf | theorem_shaped | Meron pairing gate |
| obl.mssn.split_extension_retraction | nf.mssn.mssnf | theorem_shaped | 13.1 (chain-retraction obstruction) |
| obl.mssn.rent_rule_diagonal_avoidance | nf.mssn.mssnf | theorem_shaped | 15 (repair obligations; no general diagonal-avoidance theorem claimed) |
| obl.mssn.syntactic_firewall_soundness | nf.mssn.mssnf | theorem_shaped | 14 (grammar recognition and its semantic limits) |
| obl.mssn.radical_void_container_refusal | nf.mssn.mssnf | theorem_shaped | 1 (input distinctions; no object-level void-generation theorem) |

`tsnf.boundary_nilpotence_identity` is the only obligation in this slice with a `statement` field. The words after the declaration sentence are that field, whitespace already a single line: Boundary of boundary vanishes identically on any oriented k-simplex. The `ref` is `coda_all_universe/1_the_tower/2_mathematics/lean4/k_simplex_homology.lean`. That path is not a file in this repository and is not a source anchor.

`tsnf.euler_poincare_invariance` has no `statement`. It has `status: open_proof_obligation` and a note, copied after the declaration sentence: Formal proof pending integration into repo NormalFormsCore target. The `ref` is `coda_all_universe/1_the_tower/2_mathematics/lean4/integral_homology_torsion.lean`, also not anchored here.

`ascnf.sheaf_gluing_exactness` has only `id` and `status`. No statement was invented from `definition.formal_statement`.

`mssn.rent_rule_diagonal_avoidance` and `mssn.radical_void_container_refusal` carry the contract's own limits in the section string: no general diagonal-avoidance theorem is claimed, and there is no object-level void-generation theorem. Those limits stay inside the `OPEN` rows.

`nf.coda.tsnf` is `theory_status: established`, `verification_status: executable`, `identity.status: draft`. `nf.mssn.mssnf` is `theory_status: proposed`, `verification_status: executable`, `identity.status: draft`. `nf.ai.ascnf`, `nf.fsp.bssnf`, and `nf.fsp.micnf` are `theory_status: proposed`, `verification_status: absent`, `identity.status: draft`. All five have `contract_status: draft`.

## Contracts with no proof obligation node

No node was invented where `proof_obligations` is missing or empty. Status is `identity.status`. `theory_status` and `verification_status` are `null` when the identity block omits the key. The reading note prints that omission as an em dash.

| Contract | proof_obligations | excludes_anomaly | status | theory_status | verification_status |
| --- | --- | --- | --- | --- | --- |
| nf.coda.mur_transport | key absent | gauge drift across representations, unverified descent divergence, bypassed target validation, unrecorded field erasure, and unauthorized semantic laundering | draft | proposed | absent |
| nf.compilation.cpnf | key absent | a compile step that changes meaning without a declared ledger entry | draft | null | null |
| nf.logic.qanf | key absent | a search whose quantifier alternations or step count exceed the declared bound | draft | proposed | absent |
| nf.query.spja | [] | implicit aggregate evidence, unmodeled join multiplicity drift, conflation of non-null argument counts with total row counts, or untracked group migration | draft | proposed | executable |
| nf.recursion.asrf | key absent | self-certification cycles where an actor certifies an artifact it produced, collusive identity masquerading, and cycles in the evaluation call graph | draft | proposed | absent |
| nf.representation.dbcnf | key absent | storing several rotations of one cycle as if they were different orbits, ambiguous necklace canonicalization, and conflation of periodic powers with strictly aperiodic Lyndon words | draft | established | absent |
| nf.representation.gnf | key absent | gauge drift, unverified loss of protected authority fields under representation rewrites, semantic divergence masked by byte hashes, and unrecorded schema projection loss | draft | proposed | absent |
| nf.representation.tbnf | key absent | a wire string that contains whitespace, a non-printable character, or a token outside the declared alphabet, and a string with two prefix readings | draft | proposed | absent |

`nf.compilation.cpnf` is the identity block in this slice that lacks both `theory_status` and `verification_status`. The other twelve contracts in the slice have both keys. The reading note names this contract, with `nf.operational.schema-totality`, as the two identity blocks in the corpus that omit those fields. Nothing in this intake fills the missing fields. In particular they are not recorded as executable.

`normal_forms/nf.compilation.cpnf.md` has a metadata table that says Theory Status `established` and Verification Status `executable`. The YAML embedded on that page, and `normal_forms/nf.compilation.cpnf.yaml`, omit both keys. SHA-256 of the wiki page is `f90c84aac4266fc607be24d360abada0ed7cbd60e601e3ba1768e6add89d043f`. That header is not a `proof_obligations` entry and is not given a node. The wiki obligation blocks that exist for `nf.coda.tsnf`, `nf.ai.ascnf`, `nf.fsp.bssnf`, `nf.fsp.micnf`, `nf.mssn.mssnf`, and `nf.query.spja` match the contract ids and statuses read here. The other wiki pages in the slice do not add a `proof_obligations` block.

## Plan completion is not a proof

`src.representation.plan_completion_not_contract_proof` is `PROSE_ONLY`. `docs/plans/plan_of_plans.md` calls itself a historical completion record and quotes `Ran 44 tests in 31.448s — OK`. `docs/plans/plan_03_operadic_wiring_compiler.md` says the wiring compiler was implemented and merged in PR #14 (`ce90d22`). `docs/plans/plan_04_multi_target_lowering.md` says multi-target lowering was implemented and merged in PR #15 (`dffdb87`) and describes three executable targets, one of them a `representation_transport` SQLite mode. Those sentences are not proof obligations of `nf.compilation.cpnf` or `nf.coda.mur_transport`, and they are not `depends_on` edges. The 44 tests were not run for this intake.

## Transport and the loss ledger

`nf.coda.mur_transport` asserts a descent witness `chi_F: D_target F => bar F D_source`, mandatory target verification, and refusal of un-ledgered loss. It does not list a proof obligation. `verification_status` is `absent`. A loss ledger records erased distinctions. The contract says a loss ledger does not turn a lossy projection into an isomorphic preservation, and it does not authorize a target representation without verifier acceptance. `certified_implies_authorized` is false on every contract read in this slice. `authorized_by` is null where the block is present. AuthorityEffect: None.

## Counts

| Contract | Family | Obligations | Nodes |
| --- | --- | --- | --- |
| `nf.representation.dbcnf` | representation | 0, key absent | 0 |
| `nf.representation.gnf` | transport | 0, key absent | 0 |
| `nf.representation.tbnf` | representation | 0, key absent | 0 |
| `nf.compilation.cpnf` | compilation | 0, key absent | 0 |
| `nf.coda.mur_transport` | coda | 0, key absent | 0 |
| `nf.coda.tsnf` | topology | 2 | 2 OPEN |
| `nf.query.spja` | query | 0, empty list | 0 |
| `nf.recursion.asrf` | recursion | 0, key absent | 0 |
| `nf.ai.ascnf` | experimental | 1 | 1 OPEN |
| `nf.logic.qanf` | experimental | 0, key absent | 0 |
| `nf.fsp.bssnf` | representation | 1 | 1 OPEN |
| `nf.fsp.micnf` | representation | 1 | 1 OPEN |
| `nf.mssn.mssnf` | shape | 4 | 4 OPEN |
| plans | n/a | n/a | 1 PROSE_ONLY |

Slice total: 9 OPEN, 1 PROSE_ONLY, 10 nodes. Thirteen contracts. Eight contracts contribute no obligation node.

```

## `atlas/archive/080_simplex_normal_forms_source/atlas/archive/06-simplicial-physical-and-motion-contracts.md`

- original: `atlas/archive/080_simplex_normal_forms_source/atlas/archive/06-simplicial-physical-and-motion-contracts.md`
- sha256: `a2de1ee75358f616540badb59e19cec710feff7c62c01d4ddc44f3bf413e6fc2`
- words: 4031

```markdown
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

```

## `atlas/archive/080_simplex_normal_forms_source/atlas/archive/07-studio-ir-and-recorded-evidence.md`

- original: `atlas/archive/080_simplex_normal_forms_source/atlas/archive/07-studio-ir-and-recorded-evidence.md`
- sha256: `8246dc3ca9911af07688c5d69d85376eaecce2c7fe6b273cb60bc3892e441a66`
- words: 1823

```markdown
---
series: Simplex Normal Forms Archive
date: 2026-11-15
authority_effect: None
certified_implies_authorized: false
---

# Studio, the NF-IR stack, and recorded evidence

## Abstract

Simplex-NF Studio is a FastAPI application with four workbenches. The repository records, separately, a historical NF-IR merge, a scoped correctness statement, a distribution check, and a deployment diary for `smplxnf.anomalon.com`. This paper assembles those records and stops where they stop.

## 1. The selected product

`docs/MVP_SELECTION.md` chooses Option E, Simplex-NF Studio, as the minimum viable product. The flagship is an interactive relational normalizer. Three further workbenches are the streaming BQNF simulator, the NF-IR compiler explorer, and the AI loss-ledger gateway. The same file says its latency and availability sentences are design targets where they exceed `docs/PROJECT_STATUS.md` and `docs/CORRECTNESS_SCOPE.md`. A reconciliation note dated 2026-11-02 records that HTTPS and API smoke checks had passed and that full live browser acceptance was still incomplete.

`web/app.py` implements the surface that the later status notes describe:

| Route | Role |
| --- | --- |
| `GET /healthz` | Health. The status note says the body version `0.1.0` does not identify a Git commit. |
| `GET /` and `GET /studio/` | HTML studio. |
| `GET /api/presets` | Preset catalog. |
| `POST /api/relational/normalize` | Relational synthesis workbench. |
| `POST /api/bqnf/simulate` | Streaming repair simulator. Scope in `CORRECTNESS_SCOPE.md`. |
| `POST /api/compiler/lower` | Lowering explorer. Not an arbitrary operadic DAG. |
| `POST /api/ai/lossledger` | Whitespace-token loss ledger. Not a model tokenizer. |

`web/requirements.txt` is the web extra. `web/test_api_smoke.py` is the local smoke module. Templates are `web/templates/front.html`, `index.html`, and `overview.html`.

## 2. Packaging

`docs/DISTRIBUTION.md` keeps `normal_forms/` as the source owner of YAML, SQL, and JSON. A wheel remaps those files to `normal_forms/resources/`. `normal_forms/contract_paths.py` resolves the installed tree first and the checkout during source development. The isolated smoke command is `scripts/installed_smoke.py`. The document says that smoke validates all 112 contracts, loads JSON fixtures, installs the SQL schema, serves the HTML, JS, and CSS, and exercises the four API workbenches. CI in `.github/workflows/ci.yml` runs the suite on Linux and Windows for Python 3.10 and 3.14, plus an isolated distribution job. The workflow does not deploy. A green build is not live availability and is not general mathematical correctness.

`normal_forms/README.md` assigns AuthorityEffect None to the Python tools. Exact predicates are in `normal_forms.domain`. Adapters are the rest.

## 3. Deployment diary

`docs/DEPLOYMENT.md` and `docs/PROJECT_STATUS.md` record the Render service `smplxnf-live` in Oregon on the Free plan, started with `uvicorn web.app:app`, health check `/healthz`, custom domain `smplxnf.anomalon.com`. The initial successful deploy they name is commit `f9c289cc33f91c2b653f65e6267fde0073c3cd6f` (PR #21), Python 3.14. The blueprint does not pin Python. The health identifier `smplxnf-studio` is not a commit SHA.

The diary is specific about failures that were later corrected: a DNS miss, a 404 on a Render target, a period in which the custom domain served a different application (`smplcache-live`), and then 15 HTTPS checks with certificate validation on both the Render origin and the custom domain, dated 2026-11-02. Compute is described as free, with a disclosed $0.25 per month custom-domain charge that the user approved. The note says billing was not audited.

Browser evidence is layered. Local checks found a lossy-decomposition parser bug: `(A, B), (B, C)` was flattened into one component. PR #21 preserved the two components. `node tests/test_frontend.cjs` is the test named for that handler. On the live domain, the status note says the default relational page displayed a lossless join and that the lossy preset's witness was not inspected before computer control stopped. Full live browser acceptance was incomplete at that writing.

`docs/DEPLOYMENT.md` adds a 3 November 2026 follow-up. An isolated headless pass completed functional checks and found responsive layout defects. The write-up is `docs/verification/2026-11-03-live-browser.md`, with layout fixes in `docs/verification/2026-11-03-layout-fixes.md`. The `docs/verification/` tree also holds JSON HTTP receipts from 2 November and PNG captures at 320, 390, 768, and 1280 pixels for the AI, BQNF, compiler, quickstart, and relational views, in several generations (`headless-browser`, `headless-browser-confirmed`, `headless-browser-final`, `layout-local`, `layout-local-final`). Those images are evidence of a layout pass. They are not figures for the physics contracts.

## 4. Historical plans against current scope

`docs/plans/plan_of_plans.md` records PR #5 through PR #15 and a 44-test run at `dffdb87`. The streaming plans in that list (3-hop and 4-hop pipelines, dyadic buckets, late CDC, the research forum, the AI decorators) are the ancestry of the simulator. `CORRECTNESS_SCOPE.md` is the document that says which of those ideas have a regression test and which bounds the test does not cross. In particular, region deltas are not an extremum certificate, quantile bounds are float bounds compared exactly, and SQLite lowering is not a proof of compiler correctness.

`docs/PROJECT_STATUS.md` also records a premerge figure of 232 tests on Python 3.12 and 3.14, and names hosted CI runs `41529136846` and `41537312875`. Those numbers belong to that note's date. They are not recomputed in this paper.

## Sources

`docs/MVP_SELECTION.md`. `docs/PROJECT_STATUS.md`. `docs/CORRECTNESS_SCOPE.md`. `docs/DEPLOYMENT.md`. `docs/DISTRIBUTION.md`. `docs/plans/plan_of_plans.md`. `docs/verification/`. `web/app.py`. `web/requirements.txt`. `web/test_api_smoke.py`. `normal_forms/README.md`. `normal_forms/contract_paths.py`.

---

# Docs and verification records entered

Intake slice `09-docs` pins prose already written under `docs/`. Local `docs/` is the checkout of https://github.com/dbccpage/simplex-normal-forms/tree/main/docs. Anchors use https://github.com/dbccpage/simplex-normal-forms.git and the SHA-256 of each cited file. These rows are recorded statements. They were not replayed. They are not proof dependencies. The frozen 249-case comparison already in the archive is not restated and is not a node here.

AuthorityEffect: None. certified_implies_authorized: false.

Wiki diagrams are not receipts; PROJECT_STATUS says so.

| Node | What it pins | Primary path |
| --- | --- | --- |
| src.docs.catalog_counts | 112-contract declared counts on 2026-11-02: 24 active, 87 draft, 1 deprecated; 35 executable, 75 absent, 2 missing; 48 established, 42 proposed, 11 experimental, 9 admitted, 2 missing. Counts are declarations. | docs/PROJECT_STATUS.md |
| src.docs.wiki_diagrams_not_receipts | Wiki diagrams and Certified Output are not execution receipts. Certification does not confer authority. | docs/PROJECT_STATUS.md |
| src.docs.correctness_scope | Sales-stream and SQLite lowering bounds. Region deltas are not an extremum certificate. Passing lowering tests are not a general compiler correctness proof. | docs/CORRECTNESS_SCOPE.md |
| src.docs.deploy_https_2026_11_02 | Public-live receipt 2026-11-02T22:54:43.678713+00:00, 15 of 15 HTTP 200 on https://smplxnf.anomalon.com. Does not establish browser acceptance, an SLA, or a commit id from health version 0.1.0. Deployed commit f9c289cc33f91c2b653f65e6267fde0073c3cd6f is named separately. | docs/verification/2026-11-02-public-live-http.json |
| src.docs.historical_domain_mismatch | 2026-11-02T22:25:34.3109598Z health was smplcache-live, app_commit 810fc7cf0d99, passed false. Kept as history. | docs/verification/2026-11-02-domain-service-mismatch.json |
| src.docs.ci_hosted_checks | Recorded hosted runs 41529136846 and 41537312875, plus 232 premerge tests. Not rerun. | docs/PROJECT_STATUS.md |
| src.docs.plans_are_plans | Five plan files. Plans 1–4 say implemented and merged on 2026-11-02. plan_of_plans records Ran 44 tests in 31.448s — OK at dffdb87. Not theorems. | docs/plans/plan_of_plans.md |
| src.docs.research_forum_scope | 01 calls itself an executive whitepaper. 05, October 2026, says deliberations are not formal mathematical proofs. AuthorityEffect None. | docs/research_forum/README.md |
| src.docs.browser_verification_records | Live headless report on 2026-11-03 passed 14 of 19 and failed five 390px layouts; clipping check passed false. Local final passed 29 of 29 on loopback and does not replace the live failures. | docs/verification/2026-11-03-live-browser.md |
| src.docs.distribution_bounds | Smoke check validates 112 contracts. The workflow does not deploy. A green build is not live availability or general mathematical correctness. | docs/DISTRIBUTION.md |
| src.docs.mvp_design_targets | Option E selected. The 2026-11-02 reconciliation calls latency and availability sentences design targets, not measured guarantees. | docs/MVP_SELECTION.md |

PNG files were not opened. Counts by directory: `2026-11-03-headless-browser` 14, `2026-11-03-headless-browser-confirmed` 15, `2026-11-03-headless-browser-final` 19, `2026-11-03-layout-local` 29, `2026-11-03-layout-local-final` 29. Total 106. They are layout captures for those passes, not figures for the physics contracts.

# Studio, overnight, and wiki-guide records entered

Intake text for `atlas/archive/07-studio-ir-and-recorded-evidence.md`. It was not inserted into that paper. AuthorityEffect: None. certified_implies_authorized: false. These records are prose. They are not proof dependencies.

`web/app.py` now distinguishes the single-pane front page from the studio. GET `/` returns `web/templates/front.html`. GET `/studio` redirects to `/studio/` with status 308. GET `/studio/` returns `web/templates/index.html`. Both HTML responses set `Cache-Control: no-cache`. The mounted API routes remain GET `/healthz`, GET `/api/presets`, POST `/api/relational/normalize`, POST `/api/bqnf/simulate`, POST `/api/compiler/lower`, and POST `/api/ai/lossledger`, plus static files at `/static`. Health identifies service `smplxnf-studio` at version `0.1.0`. The studio template is five tabs. Streaming Delta Repair, Constraint Trigger Compiler, and Context Token Budget Audit carry a visible Experimental label. `web/templates/overview.html` is byte-identical to `front.html` and is not returned by a route.

`web/test_api_smoke.py` names ten tests: `test_healthz`, `test_frontend_serving`, `test_relational_presets`, `test_bqnf_simulation`, `test_compiler_lowering`, `test_ai_lossledger`, `test_ddl_topological_order_and_sqlite_fk_execution`, `test_ddl_live_postgresql_validation`, `test_ddl_live_sqlserver_validation`, and `test_live_mongodb_validation`. The module main path calls only the first seven. The three live database tests skip without a client, and they fail closed when `REQUIRE_LIVE_DB_TESTS` is `1` and the client or server is missing. This pass did not re-run them. The row stays prose because a tested Python status in the derivation DAG is reserved for tests named in `code/python/test_replay_bqnf.py` with a passing receipt.

`overnight/LOG.md` is a later diary than the 2026-11-02 status note. It names GitHub Actions run `42168133446`, with `240 passed, 0 skipped` on `ubuntu-latest` for Python 3.10 and 3.14, and `33/33` browser checks. It also names baseline images `overnight/baseline/front_1280x800.png` and `overnight/baseline/front_390x844.png`, after images `overnight/after_front_1280x800.png`, `overnight/after_front_390x844.png`, `overnight/after_studio_1280x800.png`, and `overnight/after_studio_390x844.png`, plus the console, timing, and suite text files. Those checks were not replayed. The PNG files were not opened. The timing file the log calls `824 ms` records `wallClockFirstResultMs` 1538, `loadEventEndMs` 347, and `domInteractiveMs` 345. The baseline suite file records 1 failed and 231 passed. The Not done section says none of the listed unit, 600-seed, frontend, browser, and live database checks remains, and that run `42168133446` passed. That sentence is the log's claim. It does not replace the 2026-11-02 statement, in this paper and in `wiki/Project-Status.md`, that full live browser acceptance was incomplete. This intake does not choose between the two sentences.

`wiki/Home.md` says there are 112 canonical contracts and that diagrams and Certified Output labels are not execution receipts. Its directory lists 112 ids. Its regime table uses three ids that have no contract file: `nf.physics.schlafli_regge`, `nf.physics.wdw`, and `nf.physics.page_wootters`. The contract files and the directory are `nf.physics.schlafli_nf`, `nf.physics.wdwnf`, and `nf.physics.pwnf`. The same directory labels every row Extended Form, including the eleven classical contracts whose `qualifies_as_true_normal_form` flag is true. `nf.change.bqnf` and `nf.change.bqnf_fermion_sign` are stored under `normal_forms/bqnf/`, not as `normal_forms/nf.<id>.yaml`. Home, the app docstring, the studio template, and both status guides say certification does not authorize an environment.

`wiki/Project-Status.md` and `docs/PROJECT_STATUS.md` agree on 24 active, 87 draft, and 1 deprecated, and on 35 executable, 75 absent, and 2 missing. They also agree on the printed theory-status line and on the index side count of 25 active and 87 draft plus a deprecated ACNF entry. Agreement of those sentences is not a recount of the YAML and is not a receipt for every executable label.

## Cross-note for atlas/archive/08-parity-across-implementations.md

This intake does not restate or replay `evidence.frozen_python_rust_v1` or `bqnf.simulator_replay`. The overnight log's GitHub Actions counts, the smoke-test names, and the wiki status totals are separate prose records. They are not the frozen 249-case Python-to-Rust comparison, and they are not the simulator replay. The Home regime-table aliases and the Extended Form column are wording mismatches with the contract files. They are not an implementation parity result.

```

## `atlas/archive/080_simplex_normal_forms_source/atlas/archive/08-parity-across-implementations.md`

- original: `atlas/archive/080_simplex_normal_forms_source/atlas/archive/08-parity-across-implementations.md`
- sha256: `d9d7735e0143a08781e0cbdc66c52e18881dba08e30e7fe482c2d8ec34060b0c`
- words: 1324

```markdown
---
series: Simplex Normal Forms Archive
date: 2026-11-15
authority_effect: None
certified_implies_authorized: false
---

# Parity across Python, Rust, Lean, and the techne skills

## Abstract

The same normal-form vocabulary is implemented in more than one tree. This paper states the parity obligation that is actually tested, the Rust checker that a 2026-11-10 plan says does not yet exist as a single owner, the Lean identity that is proved, and three places where the skills and the contracts use different words for the same id.

## 1. The frozen Python capture

This comparison is the evidence record `evidence.frozen_python_rust_v1`. It is not a replay against the Simplex simulator. That later replay is `bqnf.simulator_replay`, with its own receipt.

The pinned file is anomalon `703dd6de38ecd1b244f19811f2957f781538e687`, path `omega_engine/crates_rs/tests/omega_solvers/fixtures/python_normal_forms_v1.json`. SHA-256 `18167a50d5cdea8cd24c0c7c09c88e4e6e7865baec2ff241d1b02592aed7ebfc`, 191004 bytes. `omega_engine/crates_rs/tests/omega_solvers/normal_forms_parity.rs` at the same commit compares `omega_solvers::cert_normal_forms::wire` with that fixture. The fixture's `freeze` string is `python-pfp-normal-forms-and-finite-dpo-v1`. Its `source_commit` field is the prefix `eb5b7d675`, which resolves in that repository to `eb5b7d675e20b23a0af0f374d9f37e7f92078e75`. The file holds 249 cases: 177 `relational`, 8 `relational_raw`, 26 `dpo`, 16 `bqnf`, 12 `micnf`, and 10 `tsnf`. The test `every_captured_case_matches` requires more than 200 cases and compares Rust answers to the captured expected values. A second test, `empty_payloads_are_refused_not_dropped`, checks that empty payloads for relational, TSNF, MICNF, and finite DPO are refusals with an error code, not dropped requests. Neither test was run for this record. The receipt is [`dag/derivations/bqnf/receipts/frozen_python_rust_v1.json`](../../dag/derivations/bqnf/receipts/frozen_python_rust_v1.json), result `not_replayed`.

The test comment states the capture conventions. Python rendered sets in hash order. The capture sorts set literals in messages, and Rust follows that sorted rendering. Python BQNF amounts were floats. The capture writes them as exact fractions, and every captured amount is dyadic. AuthorityEffect on the test module is None.

`cert_normal_forms/mod.rs` describes the crate as the finite normal-form checks and bounded graph rewriting moved from the PFP Python mathematics context. Submodules are `bqnf`, `chase`, `finite_dpo`, `micnf`, `pyrepr`, `relational`, `tsnf`, and `wire`. `wire` decodes one JSON request, runs one function, and answers `{"ok": ...}` or `{"error": {"code", "message"}}`. A refusal is a decided answer. Messages follow the retired Python text. `Refusal` carries a static code and an owned message. `Outcome<T>` is `Result<T, Refusal>`.

The PFP package `omega_engine_pfp/domain/bounded_contexts/mathematics/normal_forms/` is the Python side of that move. `relational.py` documents the host action `relational_normal_form_evaluate`. `bqnf_validator.py` defines `BqnfBoundary`, `BqnfCdcEvent`, `BqnfEvaluationResult`, and `BqnfValidator`. `topology.py` defines `verify_tsnf` and `compute_smith_normal_form`. `quantum_forms.py` defines `verify_micnf`. `contracts.py` is a Pydantic model of identity, purpose, classification, proof obligation, contract, and verification receipt. `__init__.py` lazy-loads names. These modules are callers and models. The parity test is the statement that their retired answers match the Rust wire on the frozen cases.

## 2. What the parity test does not cover

The 249 cases do not include the physics YAML family, the epistemic YAML family, the derivation tower, or the studio's SQLite lowering. `normal_forms_rust_checker.md` (status `SPEC_ONLY`, dated 2026-11-10, AuthorityEffect None) asks for one Rust checker over the relational, epistemic, evidence, and `zfnf` families, and for the retirement of the float Python evaluator. Its own reader notes, pinned to commit `ac9fdc2fdbd2fe7a2358de2d77982842acedcf2f`, say the opposite of a finished port on several rows:

- The application layer it inspected was still Python, using `sqlite3` and float amounts, under `omega_engine_pfp/infrastructure/normal_forms/`.
- Rust then had descriptor types in `omega_normal_forms/src/normal_forms.rs` and two BCNF compilers, `auto_p/src/compiler/sql_normal_form.rs` and `omega_wdp/src/sql_normal_form.rs`. Prior plan D8 picks `auto_p`.
- The claim that Rust already owned relational decisions was wrong on that reading. Functional-dependency closure and binary decomposition lived in `omega_category_theory/src/finite_functional_dependencies.rs`. Python `relational.py` was, at the time of that note, the 1NF–6NF checker. The note says to port it.
- `check_6nf` still did not compare a join dependency's heading with the schema. The example that used to show the bug was no longer constructible, because `JoinDependency.__post_init__` already requires at least two components whose union is the heading.
- Operad index shift `O4-01` was still live in Python and absent from the Rust law audit.
- YAML counts in that note are 85, then 120, then 135 files under a PFP infrastructure directory. Those counts are not the 112 distinct ids of this repository. The note sends CDT and Regge forms to papers rather than to the checker.

The `cert_normal_forms` crate is a later move of the PFP mathematics context, with a parity fixture. It should not be cited as the completion of every row in that plan. The plan's status field remains `SPEC_ONLY` in the file itself.

## 3. The SQL compiler is a BCNF profile, not the checker

`sql_normal_form.rs` lowers one AutoP profile, `sqlite_strict_text_set_v1`, through PTIR. The checker id is `autop.binary-fd-decomposition.v1`. The embedded contract bytes are a copy of `nf.classical.bcnf.yaml`, with a revision pin for line endings. The public functions are `compile_sql_normal_form` and `verify_sql_normal_form`. The artifact records Blake3 digests of the contract, the source, the instance, and the checker inputs, and it emits schema SQL, two projections, and a reconstruction query. The governance contract `auto_p_compiler_sql_normal_form.contract.yaml` names those symbols, sets authority effect to none, and caps evidence at `LocalReplay`. It explicitly does not own authority promotion or unscoped claims.

That is a checked binary decomposition for one contract profile. It is not `check_1nf` through `check_6nf`, and it is not BQNF.

## 4. Lean

Paper 06 inventories every theorem group in `BQNF.lean`, not only `d1_d0_cancellation`. The parity fixture does not mention Lean. The file header still says elaboration was not observed in that edit. A separate receipt, [`lean_build.json`](../../dag/derivations/bqnf/receipts/lean_build.json), records that the vendored copy of those bytes elaborated in this repository. That receipt does not replay `every_captured_case_matches`, and it does not replay the Simplex simulator. The simulator comparison is `bqnf.simulator_replay`. The frozen 249-case comparison remains `evidence.frozen_python_rust_v1`.

## 5. Three skill conflicts worth keeping visible

The developer skill specifies attribute closure, minimal cover, Heath decomposition `R1 = X ∪ Y`, `R2 = R \ (Y \ X)`, Bernstein 3NF synthesis, and a clean-architecture split across domain, use cases, and infrastructure. That algorithm list agrees with `relational.rs` and with `relational_advanced.py`. The same skill then defines BQNF as BigQuery Normal Form. The wiki defines BQNF as a cochain quotient. Both texts cannot be the definition of `nf.change.bqnf`.

The developer skill's sample YAML sets `verification_status: verified` and `family: classical` on BCNF. `normal_forms/nf.classical.bcnf.yaml` sets `verification_status: absent` and `family: shape`.

The reviewer skill's census is 82 ids and its data-posture enum is three values. The tester skill requires `fractions.Fraction` or exact integer counts and forbids float comparisons. The studio scope document still uses stored float bounds for quantile buckets, compared with exact half-open tests, and refuses a non-representable interval rather than using a tolerance. The tester rule and the studio implementation are different policies. The parity fixture is the place that converted the old float BQNF amounts into dyadic fractions.

The tester skill also fixes the classical boundary example the BCNF contract uses. For `R(Student, Course, Instructor)` with `{Student, Course} -> Instructor` and `Instructor -> Course`, Course is prime, so the skill says the schema is in 3NF, and Instructor is not a superkey, so it is not in BCNF. A test that fails to split those two verdicts is, under that skill, not a verifier.

## 6. Quotient descent remains an open list

`22_normal_form_quotient_descent.md` does not claim that every canonicalizer in the estate descends. It claims that descent holds where canonicalization precedes digest binding and where readback recomputes the digest, and it names `RUST-01`, `O4-01`, and `O6-1` as the gaps. The next test it asks for is to bind residual, repair, and closure digests inside `CheckedPacket::new_checked`.

## Sources

`normal_forms_parity.rs`. `fixtures/python_normal_forms_v1.json` (keys `freeze`, `source_commit`, `cases`, and the case-kind histogram). `cert_normal_forms/mod.rs` and `relational.rs`. PFP `normal_forms/*.py`. `sql_normal_form.rs`. `auto_p_compiler_sql_normal_form.contract.yaml`. `normal_forms_rust_checker.md`. `22_normal_form_quotient_descent.md`. `BQNF.lean`. The three techne skills. `normal_forms/nf.classical.bcnf.yaml`. `docs/CORRECTNESS_SCOPE.md`.

---

## Overnight and wiki records beside the frozen comparison

This intake does not restate or replay `evidence.frozen_python_rust_v1` or `bqnf.simulator_replay`. The overnight log's GitHub Actions counts, the smoke-test names, and the wiki status totals are separate prose records. They are not the frozen 249-case Python-to-Rust comparison, and they are not the simulator replay. The Home regime-table aliases and the Extended Form column are wording mismatches with the contract files. They are not an implementation parity result.

```

## `atlas/archive/080_simplex_normal_forms_source/atlas/archive/09-contract-register.md`

- original: `atlas/archive/080_simplex_normal_forms_source/atlas/archive/09-contract-register.md`
- sha256: `6a29f695f0cb9ae10680caf96b164aa24da85475803d41ec81b6331b4a8a7dbc`
- words: 3290

```markdown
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

```

## `atlas/archive/080_simplex_normal_forms_source/atlas/archive/10-wiki-merged.md`

- original: `atlas/archive/080_simplex_normal_forms_source/atlas/archive/10-wiki-merged.md`
- sha256: `f5899d5d248351eca4c938f946ff2643c45deb9497096a8dd9863b27695b0558`
- words: 6128

```markdown
---
series: Simplex Normal Forms Archive
date: 2026-11-16
authority_effect: None
certified_implies_authorized: false
sources:
  - wiki/Home.md
  - wiki/Theory-and-Cochain-Substrate.md
  - wiki/Observer-Relative-Ontology.md
  - wiki/Concrete-Examples.md
  - wiki/Relational-Geometrodynamics-and-Physics-Substrate.md
  - wiki/Project-Status.md
  - wiki/_Sidebar.md
  - wiki/_Footer.md
---

# Wiki essays, merged

## Abstract

This note merges the eight files in `wiki/` into one reading. Those files are the home index, the theory essay, the observer essay, the worked examples, the geometrodynamics essay, the 2026-11-02 status note, the sidebar, and the footer. The 112 per-form treatises are not in that folder. Home and the sidebar point at them under `normal_forms/nf.<domain>.<form>.md`, with the matching diagram `normal_forms/nf.<domain>.<form>.svg`. This note records what those eight pages declare. It does not add a theorem, and it does not re-run the engines the physics essay names.

Every page carries `AuthorityEffect: None` and `certified_implies_authorized: false`. The footer repeats that pair next to the count of 112 contracts and the name `CODA_MUR`. Diagrams and tables labeled “Certified Output” are descriptions of intended contract behavior. `wiki/Home.md` and `wiki/Project-Status.md` both say they are not execution receipts.

## 1. What the wiki is

`wiki/Home.md` calls the corpus a boundary-certified catalog of 112 contracts. It sorts them into five regimes and then, in the same page and in `wiki/_Sidebar.md`, into twenty `identity.family` groups. The family partition is not the regime partition. Short names collide: both `nf.physics.lorentzian_cdt` and `nf.relativistic.lightcone` are abbreviated `LCNF`, and both `nf.change.bqnf_fermion_sign` and `nf.physics.bqnf_fsign` are abbreviated `BQNF-FSIGN`. The id is the key.

Home’s nomenclature sentence says legacy references to `CODA_MUR` have been retired, and the next clause says representation transport is governed by `CODA_MUR` at `nf.coda.mur_transport`, with loss-ledger trigger `coda_mur.unmapped_field_drop`. The page does not name a distinct retired token.

Home’s guide list is the other four essays:

1. Theory and cochain substrate: four pillars, Heath, Fagin, Rissanen, the quotient `Q^1 = C^1 / im(d^0)`, and `CODA_MUR`.
2. Observer-relative ontology: table, relation, relvar, and boundary-relvar, plus the freshness poset.
3. Concrete examples: Python modules and the four Simplex-NF Studio endpoints.
4. Relational geometrodynamics: Regge calculus through supersymmetric CDT.

Home calls the ontology a “triad.” The ontology page itself lists four concepts. That is a wording slip on the home page.

## 2. Five regimes

Home’s regime table asks five questions.

| Regime | Question the home page asks | Ids it names |
| --- | --- | --- |
| Data at rest | Does the stored schema eliminate redundancy and reconstruct without loss? | The fourteen `nf.classical.*` contracts, from `0nf` through `6nf`, including `bcnf`, `dknf`, `eknf`, `etnf`, `nf2`, `rfnf`, and `sknf`. |
| Data in motion | Does an insert, update, or delete admit an exact local coboundary repair? | `nf.change.bqnf`, `nf.coda.gbqnf`, `nf.change.bqnf_fermion_sign`, `nf.change.rational_quotient`, `nf.change.sign_switching`, `nf.evidence.cdc`. |
| Data in representation | Do updates commute with a representation map up to declared loss? | `nf.coda.mur_transport`, `nf.representation.gnf`, `nf.compilation.cpnf`, `nf.representation.tbnf`, `nf.representation.dbcnf`, `nf.fsp.bssnf`, `nf.fsp.micnf`. |
| Data under observation | Is a claim fresh, provenance-chained, and distinguishable for observer `O_i`? | `nf.epistemic.authority`, `nf.epistemic.freshness`, `nf.epistemic.observer`, `nf.coda.eqnf`, `nf.epistemic.odnf`, `nf.epistemic.nar_nf`, `nf.ddc.terminal_partition`. |
| Cochain, topology, and physics | Does the discrete complex satisfy a nilpotent boundary, a Hodge split, a zero rational gap, and Bianchi or Regge closure? | `nf.coda.tsnf`, `nf.cochain.dhnf`, `nf.ddc.hodge_canonical`, `nf.runtime.zfnf`, `nf.ddc.dual_witness`, and the physics ids below. |

The physics links in that last row do not match the files. Home writes `nf.physics.schlafli_regge`, `nf.physics.wdw`, and `nf.physics.page_wootters`. The sidebar and the contract files use `nf.physics.schlafli_nf`, `nf.physics.wdwnf`, and `nf.physics.pwnf`. The rest of this note uses the file names.

Home’s directory table marks every row, including `1nf` through `6nf` and `bcnf`, as “Extended Form.” That column is the home page’s label. It is not a fresh reading of `qualifies_as_true_normal_form` in the YAML.

## 3. Four pillars, boundary quotient, and representation transport

`wiki/Theory-and-Cochain-Substrate.md` says a structural specification is a true normal form when four pillars hold. The pillars are taken from `normal_forms/_golden_nfs/standard.yaml` and `normal_forms/_golden_nfs/normal_form_definitions.yaml`.

1. Anomaly exclusion. The page’s examples are repeating groups (`1NF`), partial-key dependence (`2NF`), transitive dependence (`3NF`), a determinant that is not a superkey (`BCNF`), independent multivalued Cartesian bloat (`4NF`), and a join dependency that is not implied by the keys (`5NF`).
2. Lossless reconstruction. Heath (1971): a binary split `R = (XY, XZ)` is lossless under functional dependencies when `X → Y` or `X → Z`. Fagin (1977): the same split is lossless under multivalued dependencies when `X ↠ Y | Z`. Rissanen (1977): an n-ary decomposition is lossless when the join dependency holds. For discrete 1-cochains the page writes `c = d0 p + h + d1* q` over the rationals, naming `nf.cochain.dhnf` and `nf.ddc.hodge_canonical`.
3. Dependency preservation. Bernstein synthesis is the page’s example of a decomposition whose projected dependencies recover the original closure. `BCNF` is the example where a cross-component join may be required.
4. Syntactic decidability from the declared heading and constraint set, not from one accidental table body. Where the constraint family is not decidable, the page names `nf.classical.dknf` and `nf.logic.qanf` and says a bounded evaluator should emit `BudgetUnknown` or `Unsupported` rather than guess.

The same page then separates three regimes of data.

**At rest.** Classical forms, as above.

**In motion.** Over an admitted query boundary `∂Q`, a write induces a defect `ω` in `C^1`. Boundary-quotient normal form, `nf.change.bqnf`, classifies the class of `ω` in `Q^1 = C^1 / im(d^0)`:

| Defect | Route the page names |
| --- | --- |
| `ω = 0` | `Preserve`. An unrelated column outside `∂Q` leaves the view unchanged. |
| `ω = d^0 α`, so the class is zero | `Repair`. A local potential updates the view without a base-table scan. The page says this step is `O(1)`. |
| The class is nonzero and `d^1 ω = 0` | `Recompute` or `Invalidate`. The examples are a destructive `MIN` or `MAX` deletion without a priority-queue cochain, and a quantile drift past tolerance `ε`. |
| `d^1 ω ≠ 0`, or the CDC before-image or after-image is missing | `Invalidate` or `ClosureFailure`. The page says the route fails closed. |

**In representation.** `nf.coda.mur_transport` asks the square `D_target ∘ F = F-bar ∘ D_source ⊕ Loss(F)` to commute. Three clauses follow. A descent witness `χ_F` compares transporting then mutating with mutating then transporting. A sealed loss ledger, `nf.evidence.loss_ledger` and `nf.ddc.loss_ledger`, must record every unmapped attribute or coarsened precision under `coda_mur.unmapped_field_drop`; a drop without that entry routes to `LossLedgerMissing` and then `Refuse`. A transport certificate does not bypass the target verifier; the page names that failure `AuthorityLaundering` and routes it to `Refuse`.

The page’s own quadrant says this supports classification of schemas, CDC coboundary repair, and loss-ledger transport in this model. It does not say an external engine preserves a constraint unless that engine’s verifier runs. The next test it asks for is an end-to-end property test that composes a `3NF` decomposition, `BQNF` maintenance, and a `CODA_MUR` projection.

## 4. Observer-relative ontology

`wiki/Observer-Relative-Ontology.md` separates four objects that data systems often collapse.

| Object | What the page says it is | Mutability | Contracts it names |
| --- | --- | --- | --- |
| Table | A physical bag or sequence of byte rows. Duplicates, NULL markers, and order may be present. | Mutable storage | `nf.classical.0nf`, `nf.operational.schema-totality` |
| Relation | An immutable set of tuples over a typed heading. | Immutable value | `nf.classical.1nf` through `nf.classical.6nf` |
| Relvar | A named variable whose legal states are relations obeying a declared schema `Σ`. | Mutable holder of relation values | `nf.bridge.wir_relvar`, `nf.epistemic.state` |
| Boundary-relvar | An observer-scoped projection `(∂Q, O_i, SLA, Scope)` with a delta repair law and explicit refusal routes. | Stateful boundary contract | `nf.change.bqnf`, `nf.epistemic.observer`, `nf.epistemic.freshness` |

Freshness is observer-relative. The page says a read timestamp is metadata, not authority. An observer is a triple `(id, τ_max, S_auth)`: a lag budget and an authorized scope set. `O_1 ≤ O_2` when `O_1` is the more stringent observer, meaning a smaller or equal lag budget and a subset of scopes. If `O_1` admits a packet as `AuthorizedFresh`, every less stringent observer on the same chain also admits it. The implementation named on the page is `normal_forms/observer_freshness_example.py`. Missing `packet_scope` routes to `Refuse`. A missing or negative `replica_lag_seconds` routes to `ConservativeInvalidate`.

Three further forms sit on that wall:

- `nf.coda.eqnf` requires an observation map to respect a declared epistemic kernel. A leak of sub-quotient coordinates routes to `KernelViolationRefusal`.
- `nf.epistemic.odnf` separates zero pseudometric distance for one observer from ontological identity, so a coarser observer does not collapse a distinction a finer observer still carries.
- `nf.epistemic.authority` and `nf.ddc.terminal_partition` are the page’s statement of the governance wall: `AuthorityEffect: None` and `certified_implies_authorized: false` on every contract evaluation.

The page does not grant access-control privileges. The next test it asks for joins `nf.relativistic.time_sync` with `nf.epistemic.freshness` under multi-region clock skew.

## 5. Family roster

`wiki/_Sidebar.md` and the directory in `wiki/Home.md` list the same 112 ids. Counts below are the sidebar headings. Home adds a full name and a status word to each row; those status words are declarations on the home page. `wiki/Project-Status.md` then gives the catalog-wide totals in section 7. Qualification on every home-page row is the phrase “Extended Form.”

**shape (17).** `nf.classical.0nf` (`0NF`), `1nf`, `2nf`, `3nf`, `4nf`, `5nf`, `6nf`, `bcnf`, `dknf`, `eknf`, `etnf`, `nf2`, `rfnf`, `sknf`; `nf.cochain.dhnf` (`DHNF`); `nf.ddc.hodge_canonical` (`HCNF`); `nf.mssn.mssnf` (`MSSNF`).

**change (6).** `nf.change.bqnf` (`BQNF`), `nf.change.bqnf_fermion_sign` (`BQNF-FSIGN`), `nf.change.rational_quotient`, `nf.change.sign_switching`, `nf.coda.gbqnf` (`GBQNF`), `nf.mssn.bqnf` (`MSSN-BQNF`).

**coda (2).** `nf.coda.mur_transport` (`coda_mur`), `nf.pfp.pfnf` (`PFNF`).

**representation (5).** `nf.fsp.bssnf` (`BSS-NF`), `nf.fsp.micnf` (`MIC-NF`), `nf.physics.bqnf_fsign` (`BQNF-FSIGN`), `nf.representation.dbcnf` (`DBCNF`), `nf.representation.tbnf` (`TBNF`).

**transport (3).** `nf.ddc.lift_ledger` (`LNLF`), `nf.ddc.loss_ledger` (`LLNF`), `nf.representation.gnf` (`GNF`).

**compilation (1).** `nf.compilation.cpnf` (`CpNF`).

**epistemic (15).** `nf.coda.eqnf` (`EQNF`); `nf.epistemic.authority` (`ANF`), `cnf`, `efnf`, `enf`, `freshness` (`FNF`), `location` (`LNF`), `nar_nf` (`NAR-NF`), `observer` (`ObsNF`), `odnf` (`ODNF`), `onf` (`ONF`), `pvnf` (`PvNF`), `replica` (`RNF`), `snnf` (`SnNF`), `state` (`StNF`).

**authority (1).** `nf.ddc.terminal_partition` (`TPNF`).

**evidence (8).** `nf.ddc.dual_witness` (`DWNF`), `nf.ddc.refusal_receipt` (`RRNF`), `nf.evidence.cdc` (`CDCEF`), `nf.evidence.certificate` (`CertF`), `nf.evidence.ddanf` (`DDANF`), `nf.evidence.loss_ledger` (`LLF`), `nf.evidence.provenance` (`ProvF`), `nf.operational.schema-totality` (`SQL-TOTAL`).

**derivation (12).** `nf.derivation.aonf`, `apnf`, `ignf`, `irnf`, `lsnf`, `obnf`, `pdnf`, `rpnf`, `scnf`, `sernf`; `nf.ontology.ainf` (`AINF`); `nf.wdp.wdnf` (`WDNF`).

**topology (2).** `nf.coda.tsnf` (`TSNF`), `nf.ddc.context_boundary` (`CBNF`).

**physics (20).** `nf.physics.bianchi_regge` (`RBNF`), `bqnf_regge` (`BQNF-REGGE`), `cdt_fermion_sign` (`CDT-FSIGN-NF`), `cdt_kd_doubling` (`CDT-KD-DOUBLING-NF`), `cdt_matter_coupling` (`CDT-MATTER-NF`), `cdt_overlap_fermions` (`CDT-OVERLAP-NF`), `cdt_spectral_dimension` (`CDT-SPEC-NF`), `cdt_susy_witten` (`CDT-SUSY-WITTEN-NF`), `cdt_topological_charge` (`CDT-TOPO-CHARGE-NF`), `cdt_wick_mc` (`CDT-WMC-NF`), `cdt_zolotarev_overlap` (`CDT-ZOLOTAREV-NF`), `dfnf` (`DFNF`), `l1_constraint_closure` (`L1CCNF`), `lorentzian_cdt` (`LCNF`), `pachner_lp_scaling` (`L1PSNF`), `pwnf` (`PWNF`), `rcnf` (`RCNF`), `rpcnf` (`RPCNF`), `schlafli_nf` (`SIDNF`), `wdwnf` (`WDWNF`).

**relativistic (2).** `nf.relativistic.lightcone` (`LCNF`), `nf.relativistic.time_sync` (`CSNF`).

**motion (3).** `nf.motion.flow_control` (`FCNF`), `horizon_emission` (`HENF`), `locality_lrb` (`LRBNF`).

**runtime (3).** `nf.ddc.trace_merkle` (`TMNF`), `nf.runtime.mtnf` (`MTNF`), `nf.runtime.zfnf` (`ZFNF`).

**experimental (8).** `nf.ai.ascnf` (`ASCNF`), `nf.cohomology.acnf` (`ACNF`, the one home-page row marked `deprecated`), `nf.experimental.7nf`, `bell_contextuality` (`BellCNF`), `gauge` (`XGauge`), `qm_classical` (`QCNF`), `quantum_observer_ontology` (`QONF`), `nf.logic.qanf` (`QANF`).

**bridge (1).** `nf.bridge.wir_relvar`.

**query (1).** `nf.query.spja` (`SPJA`).

**recursion (1).** `nf.recursion.asrf` (`ASRF`).

**security (1).** `nf.security.efnf` (`EFNF`). Home’s full name for this row is “Epistemic-Fibration Normal Form.” The security heading on the same page says “Endogenous Fidelity & Security Boundary.” `nf.epistemic.efnf` is a different id, “Endogenous Fidelity Normal Form,” in the epistemic family.

The twenty family counts sum to 112.

## 6. Worked examples and the studio

`wiki/Concrete-Examples.md` is a runbook plus seven worked sketches. The commands it prints are:

``​`bash
pip install -e ".[web,dev]"
python -m normal_forms.catalog
python -m normal_forms.paid_revenue_example
python -m normal_forms.unverified_certificate_example
python -m normal_forms.observer_freshness_example
python -m normal_forms.reconciliation_example
python -m normal_forms.multi_hop_composition
python -m normal_forms.ai
uvicorn web.app:app --host 0.0.0.0 --port 8000
``​`

The first command validates the 112 YAML contracts against `standard.yaml`. The last launches Simplex-NF Studio. The page also names `IMPORT_GUIDE.md`, `docs/MVP_SELECTION.md`, `docs/CORRECTNESS_SCOPE.md`, and `docs/DISTRIBUTION.md` as the backing notes for the four HTTP studios. This merged note does not check that those four paths still resolve.

**Classical flattening and a 5NF witness.** `NormalFormsEvaluator.normalize_0nf_to_1nf` splits a CSV repeating group, so `(1, "Alice", "Math,Physics")` becomes two rows. `evaluate_5nf_project_join_integrity` takes a three-attribute consulting table. The page calls the check “Shell2 EXCEPT Fill2.” Adding `("Alice", "Acme", "Gadget")` is the row that closes the 3-way cycle in the fixture.

**3NF holds and BCNF fails.** The address schema is `Address(street, city, zip)` with `(street, city) → zip` and `zip → city`. Candidate keys are `(street, city)` and `(street, zip)`. Every attribute is prime, so the page says the schema passes `3NF` and fails `BCNF`, because `zip` determines `city` and `zip` is not a superkey. The split into `(zip, city)` and `(street, zip)` is the page’s lossless `BCNF` decomposition by Heath, and the page says that split need not keep every original functional dependency inside one table. The predicate it names is `street_journal_title_passes_third_and_fails_boyce_codd`.

**Six BQNF cases** on `Orders(order_id, customer_id, status, amount, updated_at)` and the view `SUM(amount)` of paid orders grouped by `customer_id`:

| Case | Event | Route |
| --- | --- | --- |
| Pending to paid, amount 100 to 120 | Exact coboundary | `Repair`, delta revenue `+120` for customer 7 |
| Paid amount 100 to 120 | Exact coboundary | `Repair`, delta `+20` |
| Paid to pending, amount 100 | Exact coboundary | `Repair`, delta `-100` |
| Timestamp only | Zero defect | `Preserve` |
| Before-image or after-image missing `status` and `amount` | Missing evidence | `Invalidate` |
| `MAX(amount)` without an extremum cochain | Limit of the substrate | `Unsupported` |

**Four hops** in `normal_forms/multi_hop_composition.py`. Hop 1 decomposes `Sales(sale_id, customer_id, customer_zip, region, amount, audit_nonce)` by Bernstein `3NF` synthesis and a Tsou-Fischer `BCNF` tree, and checks a lossless join. Hop 2 streams CDC through `bqnf_extrema.py`, `bqnf_repair.py`, and `sales_cochain.py`, with composite group keys, an `O(log K)` extremum cochain or a bounded recompute when that cochain is off, and an `ε` quantile cochain. With `dynamic_buckets=True`, overloaded buckets split down to `min_bucket_width` and under-filled dyadic siblings merge. `verify_quantile_cochain_invariants` checks mass, disjoint order, and point-to-bucket membership. Hop 3 is `CODA_MUR` projection with a sealed loss ledger and the commutation square. Hop 4 evaluates a stringency-ordered observer chain, including the claim that a fresher observer’s admission implies the next observer’s admission, and a watermark: an event inside the horizon can reopen historical quantile buckets, and an event behind the watermark routes to `LateEventExceedsWatermark` then `Invalidate`, or to `WatermarkedQuarantine`.

**AI decorators** in `normal_forms/ai.py`. Stage 0, `evaluate_wdnf_candidate_cut`, checks a support floor of at least two elements, irreflexivity, and a constructive witness, citing `nf.wdp.wdnf` and `nf.derivation.pdnf`. Stage 1, `@coda_mur_projection`, books dropped metadata, truncated token suffixes, and evicted chunks in a SHA-256 Merkle loss ledger and checks `retained + truncated = source`. The page says the token count is the count the decorator uses. `wiki/Project-Status.md` separately says AI token counts use whitespace splitting, not a model tokenizer. Stage 2, `@observer_freshness_gate`, checks the seal, `ASRF` acyclicity (`producer_identity` distinct from `evaluator_identity`), the observer lag bound, and `certified_implies_authorized == False`.

**NF-IR, four layers.** `ir_kernel.py` evaluates `NFKernelSpec(carrier, collapse_fields, protected_law_fields)` and extracts a two-row counterexample. `ir_subsumption.py` encodes `NF_A ⪯ NF_B` and drops a redundant downstream check. `ir_wiring.py` composes sequential, parallel, and guarded passes and tracks a Merkle loss chain. `ir_lowering.py` emits a Python decorator, SQLite `BEFORE INSERT` and `BEFORE UPDATE` triggers, and counterexample fixtures.

**Four studio endpoints** in `web/app.py`, which the page ties to `smplxnf.anomalon.com` and `render.yaml`:

| Endpoint | What the page says it does |
| --- | --- |
| `POST /api/relational/normalize` | `1NF`–`3NF` and `BCNF`, Bernstein and Tsou-Fischer decompositions, a tableau chase for a spurious tuple, SQLite DDL, and a Python snippet. |
| `POST /api/bqnf/simulate` | CDC with extremum cochains and dyadic quantile sketches, and a per-event route of `Repair`, `Preserve`, `Recompute`, or `Invalidate`. |
| `POST /api/compiler/lower` | Lower a functional dependency to `NFKernelSpec`, run dead-check elimination, emit SQLite triggers, and check the carrier. |
| `POST /api/ai/lossledger` | Run the two decorators and check token conservation and the Merkle seal. |

The page’s quadrant limits this to the fixtures and randomized schemas in `tests/`, with `AuthorityEffect: None`. It does not stand in for production concurrency control or distributed consensus. The next test it asks for is concurrent writers against a persistent SQLite WAL.

## 7. Geometrodynamics essay

`wiki/Relational-Geometrodynamics-and-Physics-Substrate.md` is the long physics guide. It presents a tower: a combinatorial complex, then Regge calculus (`RCNF`), the Schläfli identity, `BQNF` under Pachner moves, Wheeler-DeWitt (`WDWNF`), and Page-Wootters (`PWNF`). Later sections add Lorentzian CDT, a Wick-rotated sampler, spectral dimension, an L1 constraint recreation, matter and lattice gauge fields, joint linear programs under Pachner moves, the fermion sign, Kähler-Dirac doubling, overlap fermions, a Zolotarev approximation, topological charge, and a supersymmetric Witten index.

The essay names Python modules, a SQL schema, and Lean declarations as its checks. The paths it repeats are `regge_wdw_evaluator.py`, `databases/regge_wdw_schema.sql`, `lean4/ReggeWdwCore.lean`, `cdt_monte_carlo_sampler.py`, `cdt_spectral_dimension.py`, `cdt_matter_coupling.py`, `pachner_lp_scaling.py`, and one evaluator module per later section (`cdt_fermion_sign_evaluator.py`, `cdt_kd_doubling_evaluator.py`, `cdt_overlap_evaluator.py`, `cdt_zolotarev_evaluator.py`, `cdt_topological_charge_evaluator.py`, `cdt_susy_witten_evaluator.py`). It also names `coda_all_universe/normal_forms`, `coda_atlas/F004_papers/...`, and `1_physics`. Those paths are citations on the wiki page. This note does not re-execute them. Where the page says a Lean file “elaborates cleanly” or a pytest module “passes,” that sentence is the page’s report of a run it already claims, not a new run.

Two physics ids in the home directory have no section of their own in this essay: `nf.physics.dfnf` and `nf.physics.rpcnf`. `nf.physics.cdt_wick_mc` is the sampler in section 10 of the essay, and it is absent from the essay’s list of eleven YAML files in section 8.

The essay’s own test totals do not agree with each other. Section 8 says 67 of 67 tests in `1_physics` and 207 of 207 in a tower suite. Section 12 says 10 tests in `test_gr002_recreation.py` in 0.57s, then 58 of 58 in `1_physics` and 198 of 198 in the tower. Sections 19 and 20 say the `normal_forms` suite passed 111 of 111 and a tower suite passed 382 of 382. `wiki/Project-Status.md`, dated 2026-11-02, says 232 tests passed in premerge Python 3.12 and 3.14 runs. These are successive sentences on the wiki. They are not one receipt.

### 7.1 Regge geometry, Schläfli, and Pachner routing

Squared edge lengths are the configuration variables. A Euclidean `n`-simplex is admitted only when the Cayley-Menger determinant gives a strictly positive squared volume and the triangle inequality holds. The page writes `V_n^2` from that determinant with the sign `(-1)^(n+1) / (2^n (n!)^2)`. A violation is refused under `RCNF` (`nf.physics.rcnf`).

Curvature sits on hinges of dimension `n-2`. In 3D the hinge is an edge and the deficit is `2π` minus the sum of face angles. In 4D the hinge is a triangle and the deficit uses dihedral angles. For a regular tetrahedron of unit edge length the page gives dihedral angle `arccos(1/3)`, about `1.230959417` radians, and a deficit `2π - 3 arccos(1/3)`, about `2.590240974` radians, for the configuration it describes as three tetrahedra per hinge.

The Regge action is the sum of hinge area times deficit, minus `Λ` times simplex volume. The Schläfli identity on the page is `Σ_h A_h dε_h = 0`, so the variation that remains is the discrete Einstein equation relating deficit, area, and volume derivatives along an edge. `nf.physics.schlafli_nf` is the contract. The numerical bar the page states for an interior edge deformation is an absolute sum at most `10^-9`.

Pachner moves on the page are `1↔4` and `2↔3` in the tetrahedron language of section 4, and later `1→5`, `2→4`, and `3→3` in the 4-simplex language of section 14. `nf.physics.bqnf_regge` routes a local gauge displacement of a vertex to an exact repair, a topology or curvature change to a bounded recompute, and a non-manifold vertex, a self-intersection, or a Schläfli violation to refusal.

### 7.2 Wheeler-DeWitt and Page-Wootters

The page states the Wheeler-DeWitt equation as `H-hat |Ψ⟩ = 0`, and therefore a vanishing Schrödinger time derivative on physical states. `nf.physics.wdwnf` admits a state when the residual norm is at most `10^-9`. `nf.physics.pwnf` splits the global space into clock and system. The relative state is the partial inner product with a clock reading, and the page asks that state to step by a unitary on the system. The SQL sketch selects `clock_idx`, `system_idx`, and `amplitude` from `WdwGlobalState`. The three checks named are the kernel residual, a positive entanglement entropy of the system, and the unitary step.

### 7.3 What the page says it recovered from arXiv:1904.01966

The page attributes the source to Neves, de Souza, Fabris, Romero-Rochín, Santos, and Batista, arXiv:1904.01966v1. It states a discrete Riemann tensor `R_αβμν = ρ_p ε_p U_αβ^p U_μν^p`, antisymmetry in each pair, a Ricci contraction, and scalar `R = 2 ρ_p ε_p`. It says `regge_wdw_evaluator.py` and `test_arxiv_1904_01966_riemann_ricci_recovery` match that scalar to within `10^-12`.

The first Bianchi identity is the cyclic sum of the Riemann tensor set to zero. The page names a Lean declaration `discrete_first_bianchi_identity` and a numerical check under `10^-14`. The second identity is bone closure `Σ_p ε_p U^p = 0`, then a discrete divergence set to zero. The Lean name is `discrete_second_bianchi_from_bone_closure`, with a SQL view `DiscreteSecondBianchiView` and a bar of `10^-12`. The vacuum Einstein residual, under the Schläfli condition, is checked by `DiscreteEinsteinResidualView` at the same bar.

### 7.4 Lorentzian CDT

`nf.physics.lorentzian_cdt` types edges by the sign of squared length: spacelike inside one Cauchy slice, timelike between slice `t` and `t+1`. Four-simplices are typed `(4,1)`, `(3,2)`, `(2,3)`, and `(1,4)` by how their vertices split across the two slices. Causal moves that keep the spatial Euler characteristic route to `ExactRepair`. A move that changes that characteristic, or a closed timelike curve, routes to `ClosureFailure`. The Lean names on the page are `lorentzian_cdt_causal_move_routes_to_repair`, `lorentzian_cdt_topology_breach_routes_to_refusal`, and `lorentzian_cdt_ctc_routes_to_refusal`.

### 7.5 Engines named in the first verification block

Section 8 of the essay lists eleven YAML files: `rcnf`, `schlafli_nf`, `bqnf_regge`, `wdwnf`, `pwnf`, `bianchi_regge`, `lorentzian_cdt`, `cdt_spectral_dimension`, `l1_constraint_closure`, `cdt_matter_coupling`, and `pachner_lp_scaling`. It lists the SQL schema above, the Python modules above, and a Lean file that it says elaborates under Lean 4.34.0 with no unproved axioms beyond `{propext, Quot.sound}`. The declarations it names there include triangle inequality, Schläfli variation, BQNF repair and refusal, the Page-Wootters step, Riemann antisymmetry, both Bianchi identities, the three Lorentzian routes, return-probability facts, a dimensional-reduction witness, `U(1)` gauge invariance, nonnegative scalar Dirichlet energy, and three obstruction registers: `QuantumContinuumSpacetimeObstruction`, `SpectralDimensionFiniteVolumeObstruction`, and `MatterBackreactionGeometricCollapseObstruction`.

The claim-hygiene block in that part of the essay says the checks support evaluation of those identities on finite tables, foliation-preserving CDT moves, positive Boltzmann weights after a Wick rotation, a spectral-dimension crossover, gauge invariance to `10^-12`, and preservation of that crossover under moderate matter coupling. It says the same checks do not remove the continuum diffeomorphism obstruction, do not produce a continuum 4D de Sitter phase, do not give unique Einstein solutions on non-convex complexes, do not remove MCMC sampling uncertainty, do not support asymptotic safety, do not derive Standard Model masses, and do not prevent geometric collapse at super-critical coupling. The narrow claim is the finite simplicial and finite-matrix setting, with residuals at most `10^-12` where the page states that bar.

The essay’s closing quadrant, after section 20, is shorter. It supports algebraic and numerical checks inside the declared finite schemas. It is not empirical evidence about quantum gravity in nature or about continuum general relativity beyond those complexes. The narrow claim is that the evaluators classify a configuration as admissible (`Preserve` or `Repair`) or obstructed (`Refuse` or `ClosureFailure`). The next test it asks for is a scaling run of `(2,3)` and `(3,2)` Pachner moves on 4D Lorentzian complexes.

### 7.6 Wick rotation and spectral dimension

`nf.physics.cdt_wick_mc` continues timelike squared lengths to positive Euclidean lengths and samples `exp(-β S_E)` with Metropolis-Hastings. Acausal proposals get acceptance probability 0. The page says the mean Einstein residual scales like `1/sqrt(β)` and the variance like `1/β`. The reported samples are about `9.05` mean and `8.20` variance at `β = 0.1` (`QUANTUM_FLUCTUATION_DOMINATED`), and about `0.10` mean and `0.002` variance at `β = 500` (`CONVERGED_TO_CLASSICAL_EINSTEIN`). The SQL view it names is `ViewCdtSemiclassicalConvergence`.

`nf.physics.cdt_spectral_dimension` diffuses a lazy random walk on the dual graph of 4-simplices so that odd steps on a bipartite dual graph do not force the return probability to zero. Spectral dimension is `-2 d log P / d log τ`, estimated by a central log difference for `τ ≥ 2`. The page’s four regimes are Planckian `τ = 1..3` with `d_s` about `1.8` to `2.4`, a transition, macroscopic `τ = 10..35` with `d_s` about `3.5` to `4.2`, and finite-volume saturation at `τ ≥ 50` where `d_s` falls toward 0 because `P` approaches `1/N`. It cites Ambjørn, Jurkiewicz, and Loll, Phys. Rev. Lett. 95, 171301 (2005), and writes `d_s(τ) = a - b/(c+τ)` with `a` about `4.02`, a Planckian intercept about `1.80`, and `c` about `8`. `ViewCdtSpectralDimensionalReduction` checks `d_s(2)` in `[1.5, 2.5]`, `d_s(25)` in `[3.5, 4.5]`, and a gap of at least `1.5`.

### 7.7 Nine GR-002 findings

Section 12 says nine findings from a GR-002 note were recreated under `nf.physics.l1_constraint_closure`. The page’s numbers, which it presents as exact matches, are:

1. A pure gauge shift `ω = [1, -2, 1]` has quotient cost 0 and a duality gap under `10^-14`. The cycle `ω = [1, 1, 1]` has cost `3`, dual witness `[1, 1, 1]`, and gap `0`.
2. Regular `S^4 = ∂Δ^5` at edge length 1 has dihedral `arccos(1/4)` and deficit `2π - 3 arccos(1/4)`, with `‖d2 ε‖_1 = 0`. One edge at length `1.1` yields `‖d2 ε‖_1` about `1.9565652080`.
3. Regular `S^3` has edge deficit about `2.59030706` and a Hamiltonian residual about `103.61228221`. Encoding that residual as a coboundary hides it (`Φ = 0`). The joint block system keeps the cost.
4. Over the rationals, `ω = [1/1000001]` with difference operator `[-1, 1]` has exact gap `0/1`. The 3-cycle again has cost `3/1` and gap `0/1`.
5. One oriented 2-simplex has Hodge-Dirac Laplacian `3 I_3`, Witten index equal to Euler characteristic `1`, and trace `9`. Two glued triangles have eigenvalues `{2, 2, 4, 4, 4}`, trace `16`, and index `1`.
6. Linear energy `|φ|` fits with `R^2 = 1` against a quartic double well near `0.985563`, with the minimum at the origin. The page says this rules out a Mexican-hat break in that linear `ℓ^1` model.
7. Five triangles on one edge, local update to `-2/3`, increases the curl from `5` to `20/3`. The loss ledger records `0` canceled mass.
8. Ponzano-Regge: spin `j = 1` has semiclassical phase about `11.078635`. A spin perturbation has `|ΔS|` about `1.363496`, under the page’s Schläfli path bound `π`.
9. Five quarantine receipts `GR-QRN-7.1` through `7.5`, all marked `QUARANTINED_FALSIFIED`, covering gauge-group forcing, a Higgs vacuum value, a SUSY scale, a fine-structure wall, and dark matter. The page calls these falsification receipts for speculative climbs. It does not say those physical hypotheses were tested outside the table.

### 7.8 Matter, gauge fields, and Pachner scaling

`nf.physics.cdt_matter_coupling` puts a scalar and compact `U(1)` or `SU(2)` links on the complex. Plaquette phases cancel under local vertex rotations because the boundary of a boundary is zero, and the page’s bar on the Wilson-action change is `10^-12`. Scalar Dirichlet energy is nonnegative and zero only for a uniform field. Moderate coupling (`κ_φ ≤ 1`, `β_g ≥ 0.5`) keeps `d_s(2)` about `2.00` and `d_s(25)` about `3.85`. Super-critical coupling (`κ_φ > 5` or `β_g < 0.1`) is the page’s geometric-collapse regime, with `d_s` about `0.5`.

`nf.physics.pachner_lp_scaling` starts from `∂Δ^5`, six 4-simplices, Euler characteristic `2`, and applies `1→5`, `2→4`, and `3→3` moves that the page says preserve `χ`. The joint unknown is a pair `(p, H_⊥)` with block coboundary `(d0 over 0)`. Primal and dual linear programs are required to meet within `10^-9`, with a dual witness of infinity-norm at most `1`. From `N_4 = 6` through the page’s tiers `12, 24, 48, 96+`, the page reports a solve-time exponent between `0` and `0.5`, mean solves under `10 ms`, and a zero duality gap, audited by `ViewL1PachnerScalingAudit`.

### 7.9 Fermions, doubling, overlap, charge, and supersymmetry

`nf.physics.cdt_fermion_sign` uses an anti-Hermitian hopping operator at zero chemical potential, so the page says the determinant is positive, and a chemical potential or a flux loop to produce a sign. An involution that is an involution, has no fixed point on a nonzero weight, reverses the sign, and preserves the action pairs the ensemble to total weight zero (`ExactCancellation`). Without that involution the page bounds the average sign by one minus the quotient defect over the `ℓ^1` mass, and it says the average decays as `exp(-β V_4 Δf)`. The obstruction name is `FermionSignProblemComplexityObstruction`. The page cites Troyer and Wiese (2005) for the claim that a generic fermion sign problem is NP-hard, and it classifies the gap as `OpenSignObstruction`. The pytest report on the page is 8 of 8 in `test_cdt_fermion_sign.py`.

`nf.physics.cdt_kd_doubling` counts `dim Λ*(R^4) = 16`, four Dirac spinors, and a species factor of `4`. An orientifold and a rank-4 idempotent projector isolate one spinor in flat space. Boundary nilpotence `d_{k+1} ∘ d_k = 0` is the page’s machine-precision check. On a flat simplex the Dirac-Kähler operator commutes with the projector (`MinimalSpinorRecovered`). On a curved CDT complex the commutator exceeds `10^-4`, and the page contrasts Euler characteristic `χ = 2` with a vanishing Â-genus, under the name `KahlerDiracTopologicalSpinObstruction`. The pytest report is 8 of 8 in `test_cdt_kd_doubling.py`.

`nf.physics.cdt_overlap_fermions` replaces naive chiral anticommutation with the Ginsparg-Wilson relation `D γ5 + γ5 D = a D γ5 D`, then Lüscher’s modified chiral variation, which the page says leaves the action invariant to `10^-12`. The overlap operator is `D_ov = (1/a) (I + γ5 sgn(H_w))` with a Wilson term that the page says lifts 15 doublers when the bare mass sits in `(0, 2r/a)`. The index `(1/2) Tr(γ5 a D_ov)` is an integer on a gapped complex. A spectral gap of at least `0.2` routes to `ExactChiralOverlapPreserved`. A closing gap routes to `GinspargWilsonLocalityObstruction`. The pytest report is 8 of 8 in `test_cdt_overlap_fermions.py`.

`nf.physics.cdt_zolotarev_overlap` approximates the sign function by a Zolotarev rational of degree `(2m+1, 2m)` and a multi-shift conjugate gradient, with cost `O(N_iter · nnz(D_w))` against a dense `O(N^3)` diagonalization. At degree `m = 10` and `ε ≥ 0.05` the page says the minimax error is at most `4.99×10^-9` and the Ginsparg-Wilson residual is at most `10^-8`. A vanishing spectral gap is `ZolotarevSpectralStiffeningObstruction`. Deflating modes below a cutoff restores a condition number at most `10` and the verdict `SubcubicZolotarevCertified`. The pytest report is 8 of 8 in `test_cdt_zolotarev_overlap.py`.

`nf.physics.cdt_topological_charge` sets topological charge `Q` to that overlap index and says the trace identity forces `Q` to an integer within `10^-14`. Susceptibility is the variance of `Q` divided by 4-volume. The page says the variance scales extensively (`γ` about `1`) and `χ_t` stays in `(0, 1)`. A smooth instanton keeps the joint Wheeler-DeWitt defect at most `10^-8` (`TopologicalTunnelingWdwCertified`). Violent simplicial tearing leaves a defect above that bar because a coboundary in `C^1` does not screen a scalar curvature kick in `C^0` (`TopologicalSusceptibilityWdwBreachObstruction`). The page also says `GenesisFspBridge.lean` compiles with no `sorry` and no synthetic axioms, and that this supports 16 deductive stages ending at the Troyer-Wiese obstruction. The pytest report is 8 of 8 in `test_cdt_topological_charge.py`.

`nf.physics.cdt_susy_witten` sets `{Q, Q†} = 4 H_SUSY` with `Q^2 = 0`, so the Hamiltonian is nonnegative and a supersymmetric ground state has energy 0. Excited states pair, and the Witten index reduces to `n_B^0 - n_F^0`, independent of `β`. The Nicolai map makes the fermion determinant equal a real Jacobian, so the page says the sign is `+1` on unbroken geometries. The super-Wheeler-DeWitt defect bar is again `10^-8`. A gravitino mass, a boundary mismatch, or a torn hinge is `SusyBreakingSignResurgenceObstruction`, with the average sign falling below 1. The pytest report is 9 of 9 in `test_cdt_susy_witten.py` and 9 of 9 in `test_fsp_cdt_susy_witten.py`.

## 8. Project status on 2026-11-02

`wiki/Project-Status.md` is a dated evidence note, not a plan of further normal-form work. It says the web MVP, correctness fixes, packaging, and a lossy-preset browser fix are merged, and that Simplex-NF Studio is deployed on its own Render service. HTTPS and API checks passed. Full live browser acceptance did not.

| Area | What the page records |
| --- | --- |
| MVP | PR #17 merged at `489f3e1`. |
| Correctness | PR #18 merged at `d59f890`. Tracked-field matching, exact quantile membership, and per-region repair receipts were corrected. |
| Packaging and CI | PR #19 merged at `da498e5`. |
| Tests | 232 tests passed in premerge Python 3.12 and 3.14 runs. Hosted CI on merged main, run `41529136846`, passed. |
| Local HTTP | 15 smoke checks on 2026-11-02, two clients, two repetitions of five API cases. |
| DNS | CNAME `smplxnf` to `smplxnf-live.onrender.com`, seen at resolver `1.1.1.1` at 22:07 UTC, TTL 3600. |
| Browser fix | PR #21 merged at `f9c289c`. Five CI jobs in run `41537312875` passed at `d2e331a`, with the same merge tree. |
| Render | Service `smplxnf-live`, id `srv-dbkh1v3ncjis73bbg3ug`, Oregon, Free compute, deployed `f9c289cc33f91c2b653f65e6267fde0073c3cd6f`. |
| Origins | 15 of 15 HTTPS checks at `https://smplxnf-live.onrender.com` at 22:39 UTC, and at `https://smplxnf.anomalon.com` at 22:54 UTC. |
| Live browser | The default relational result was inspected. The rest of the checklist was stopped at the user’s request. |

The page treats an older handoff of 136 pytest items and 89 unittest methods, and any instruction to merge PR #17, as historical. A Render blueprint is configuration, not evidence that a service exists. At 22:25 UTC a response identified SmplCache rather than Studio. The page says that mismatch was corrected by moving the Simplex domain to its own service, that SmplCache stayed healthy as `smplcache-live` at app and engine commit `810fc7cf0d99`, and that no Studio POST was sent to it during the failed identity check. The user chose Free compute and a disclosed `$0.25` per month custom-domain charge. Billing was not audited. The smoke results do not state a cold-start time, a sustained capacity, or a latency SLA. The health identifier is `smplxnf-studio`, which is not the Render resource name. The page points at a deployment receipt on branch `codex/render-deployment-receipt` under `docs/verification/2026-11-02-deployment.md`.

Catalog totals on the same page: all 112 contracts pass structural catalog checks. Identity metadata says 24 active, 87 draft, and 1 deprecated. Verification status says 35 executable, 75 absent, and 2 missing. Theory status says 48 established, 42 proposed, 11 experimental, 9 admitted, and 2 missing. The catalog index separately lists 25 active and 87 draft entries, and lists deprecated `ACNF` in both the draft list and the deprecated list. The page says these are declared statuses. `verification_status: absent` does not establish an executable result. A claim-word scan does not establish correctness or originality. No metadata status confers operational authority.

The same page limits the streaming API to the bounded model it points at in `docs/CORRECTNESS_SCOPE.md`. The compiler workbench demonstrates functional-dependency lowering and a constructed subsumption comparison, not an arbitrary wiring DAG and not compilation of the whole catalog.

The next work the page lists is unfinished browser acceptance (lossy witness, streaming with the cochain on and off, compiler output, AI output, quickstart links, console, and responsive layout), a fresh HTTPS run after later deploys with a SHA recorded independently of `/healthz`, a fetch of `/api/presets` because older `preset_id` examples do not match, and an audit that replaces generic wiki examples with executable witnesses. It says catalog size does not establish implementation breadth.

## 9. Where the eight pages disagree

These disagreements are inside the wiki folder. This note does not pick a winner.

- Home’s regime-5 links `nf.physics.schlafli_regge`, `nf.physics.wdw`, and `nf.physics.page_wootters` do not match `nf.physics.schlafli_nf`, `nf.physics.wdwnf`, and `nf.physics.pwnf` in the sidebar and in the physics essay.
- Home calls the ontology a triad. The ontology page lists four rows.
- Home’s qualification column says “Extended Form” on every contract, including the classical forms the theory page treats as the true-normal-form examples.
- Home’s security heading and the full name of `nf.security.efnf` do not use the same words, and that id is not `nf.epistemic.efnf`.
- The physics essay’s pytest totals (67, 58, 111, 207, 198, 382) do not match each other or the status page’s 232.
- The physics essay’s “eleven active contracts” are a verification list. Home marks the physics rows `draft`. “Active” in that essay heading is not `identity.status: active`.
- `nf.physics.dfnf` and `nf.physics.rpcnf` are in the roster and have no section in the physics essay.
- Concrete examples describe AI token conservation as exact additive equality. The status page says those counts are whitespace splits, not a model tokenizer.
- The status page’s index count is 25 active plus 87 draft, while the identity-metadata count is 24 active, 87 draft, and 1 deprecated, with `ACNF` appearing in both the draft list and the deprecated list.

## 10. Claim boundary for this note

What this note supports is a single reading of the eight wiki files: the five regimes, the four pillars, the boundary-quotient routes, the representation-transport square, the four-object ontology, the 112-id roster, the worked examples, the physics essay’s declared finite-model checks, and the 2026-11-02 deployment note.

What it does not support is a new proof, a new test run, or operational authority. A sentence in the physics essay that names a Lean declaration or a pytest count remains that page’s report.

The narrowest claim is that the eight files tell one catalog story, with the disagreements in section 9 left visible, and that the per-form pages and diagrams live beside the contracts in `normal_forms/`.

The next test the source pages themselves still ask for, and that this note does not perform, is the composition of a `3NF` decomposition with `BQNF` maintenance and `CODA_MUR` transport, the clock-skew join of time-sync and freshness, concurrent SQLite writers, and the Pachner scaling run on 4D Lorentzian complexes.

```
