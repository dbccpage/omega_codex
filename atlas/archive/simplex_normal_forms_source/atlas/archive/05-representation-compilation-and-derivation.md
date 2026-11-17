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
