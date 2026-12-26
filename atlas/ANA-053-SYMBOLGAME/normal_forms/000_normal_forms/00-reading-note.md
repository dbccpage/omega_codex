---
series: Simplex Normal Forms Archive
date: 2026-11-15
authority_effect: None
certified_implies_authorized: false
---

# Reading note for the archive papers

This directory holds a research-style reading of the normal-form corpus. The papers do not add theorems. They record what the sources declare, where an implementation checks a declaration, and where the sources disagree. External files are pinned by repository, full commit, path, and identifier in the source table. The Atlas entry point is [`../atlas/atlas.md`](../atlas/atlas.md). The claim ledger is [`../atlas/atlas_claim_ledger.md`](../atlas/atlas_claim_ledger.md).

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
