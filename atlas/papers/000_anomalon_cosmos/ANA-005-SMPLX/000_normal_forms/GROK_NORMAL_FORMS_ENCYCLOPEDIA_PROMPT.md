# Master Prompt & Subprompts for Grok: Omega Codex Normal Forms Encyclopedia, Python Parity Suite, Systems Triage & IR Research DAG

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Terms (`holds_on`, `supplies_terms`, `Receipt`):** This prompt package has force only on its declared workspace inspection **terms**:
- `holds_on`: the disk-verified inventory in [`normal_forms/root_normal_forms_index.yaml`](normal_forms/root_normal_forms_index.yaml) (`121` unique `nf.*.yaml` contracts + `1` duplicate `normal_forms/bqnf/bqnf_fsign_contract.yaml` + `32` supporting files under root `normal_forms/`), the `11` educational papers under [`education/`](education/00-reading-note.md), the Atlas under [`atlas/atlas.md`](atlas/atlas.md), the Python tree under [`code/python/`](code/python/pyproject.toml), the Lean 4 modules under [`lean4/`](lean4/SimplexNf.lean) and `fm/lean/NormalForms/`, the DAG under [`dag/derivation_dag.json`](dag/derivation_dag.json), and the read-only Rust reference crate `code/rust/checks/normal_forms/`.
- `supplies_terms`: one copy-pasteable Master Prompt (`PART I`) and five modular Subprompts (`PART II`) directing Grok to construct a unified **Encyclopedia of Omega Codex Normal Forms**, complete exact-arithmetic Python support and falsifying tests, produce a concrete systems-integration map and pruning/deletion triage register, and upgrade the Normal Forms DAG into an actionable research tool for designing future Normal Forms across Intermediate Representations (IRs) in Omega Codex and the Woland Swarm.
- Prompt text and external model proposals carry `AuthorityEffect: None` (`certified_implies_authorized: false`) until verified by executable code, tests, Lean elaboration, and human review.

---

## PART I — Copy-Pasteable MASTER PROMPT for Grok

````markdown
You are acting as the Lead Normal Forms Architect and Formal Systems Researcher for `omega_codex`. Your task is to read **every** educational document, Python module and test, Lean 4 formalization, DAG file, and root `normal_forms/` contract in this repository, and produce:

1. **A Definitive Encyclopedia of Omega Codex Normal Forms** (`atlas/papers/000_anomalon_cosmos/ANA-005-SMPLX/000_normal_forms/encyclopedia/`).
2. **Complete, Verified Python Implementations and Falsifying Tests** (`atlas/papers/000_anomalon_cosmos/ANA-005-SMPLX/000_normal_forms/code/python/`).
3. **An Omega Codex & Woland Swarm Systems Integration Map** (`SYSTEMS_INTEGRATION_MAP.md` + `systems_integration_map.yaml`).
4. **A Triage & Deletion Register for Useless, Redundant, or Contradictory Normal Forms** (`USELESS_AND_REDUNDANT_NFS.md` + `useless_and_redundant_nfs.yaml`).
5. **An Upgraded Normal Forms Derivation & IR-Research DAG** (`atlas/papers/000_anomalon_cosmos/ANA-005-SMPLX/000_normal_forms/dag/`) designed to guide the invention and verification of **new Normal Forms for Intermediate Representations (IRs) of all kinds** across Omega Codex code and the Woland Swarm.

---

## 0. Constitutional Terms, Claim Hygiene, Protection Fence & Exactness Rules

1. **Terms Vocabulary (`AGENTS.md` / `.agents/AGENTS.md`):**
   - Results hold only **on terms** (`Terms`, `holds_on`, `supplies_terms`, `Receipt`).
   - Do not use certainty-claiming substitutes or prose "admission" in new writing (preserve existing code/contract identifiers verbatim when citing them).
2. **Authority Firewall (`AuthorityEffect: None`):**
   - Every Normal Form evaluator, encyclopedia entry, Python check, Lean theorem, DAG node, and LLM recommendation carries `AuthorityEffect: None` and `certified_implies_authorized: false`.
   - Certification or normal-form compliance never mints execution authority.
3. **Claim Hygiene (Strict):**
   - Never use forbidden hype words in prose (`"proves"`, `"guarantees"`, `"mathematically verifies"`, `"fundamentally"`, `"true intelligence"`, `"impossible"`, `"universal"`, `"flawless"`, `"perfectly"`, `"clearly"`, `"obviously"`, `"simply"`, `"merely"`, `"weaponized"`) unless quoting an existing contract/source defect verbatim.
   - Every encyclopedia entry, triage note, and summary section must state four separate points:
     1. What the evidence supports.
     2. What it does not support.
     3. The narrowest defensible claim.
     4. The next test or proof needed.
   - Keep **True Normal Forms** (`qualifies_as_true_normal_form: true`, strictly relational project-join / dependency preservation) strictly distinct from **Extended Form Contracts** (`qualifies_as_extended_form: true`, canonicalization, anomaly exclusion, boundary/cochain quotients, or typed refusal routing).
4. **Protection Fence (Zero Premature Deletion):**
   - **READ-ONLY Reference Estates:** `code/rust/` (including `code/rust/checks/normal_forms/` and `code/rust/checks/checks_g03/`), root `normal_forms/` (until explicit human sign-off on deletion candidates), `fm/lean/NormalForms/` (shared build mirror imported by `lakefile.toml` and `fm/lean/`), `experiments/`, and root `AGENTS.md`.
   - Do **not** delete any root `normal_forms/` contract file during analysis; instead record `DELETE_CANDIDATE` / `MERGE_INTO_<target>` recommendations with exact dependency checks in `USELESS_AND_REDUNDANT_NFS.md` / `.yaml` for author sign-off.
5. **Exact Arithmetic & Verification Discipline:**
   - **Python (`py -3.12`):** Use exact `int` and `fractions.Fraction` in all canonical/decision logic; forbid `float` in state hashes or routing; enforce `assert type(val) is bool` (rejecting `0`/`1` coercion); forbid `MagicMock` / `unittest.mock`; run pytest with an explicit `--basetemp` cleaned afterward.
   - **Lean 4 (`leanprover/lean4:v4.33.0`):** Core `Init` only (no Mathlib in Codex-spine modules), zero `sorry`, zero custom axioms, explicit `#print axioms`.

---

## 1. Complete, Disk-Verified Corpus Map (Read Everything Below Before Designing)

### A. Root Normal Forms Contract Estate (`normal_forms/` & Index)
- **Master Index Created for You:** `atlas/papers/000_anomalon_cosmos/ANA-005-SMPLX/000_normal_forms/normal_forms/root_normal_forms_index.yaml`
  - Lists all **121 unique `nf.*.yaml` contracts** (`32` listed under `active`, `89` under `draft`, `1` under `deprecated` — note `nf.cohomology.acnf` appears in both `draft` and `deprecated` in `normal_forms/index.yaml`, while `identity.status` gives `31 active`, `89 draft`, `1 deprecated`; `11` carry `qualifies_as_true_normal_form: true`), with companion `.md` and `.svg` files and SHA-256 digests.
  - Also indexes the duplicate `normal_forms/bqnf/bqnf_fsign_contract.yaml` (duplicate of `normal_forms/nf.physics.bqnf_fsign.yaml`), `normal_forms/index.yaml`, `normal_forms/nf_domain_index.yaml`, `normal_forms/contract_catalog.md`, `normal_forms/exhaustive_candidates.sql`, `normal_forms/llm_turn_v1.schema.json`, `normal_forms/loss_ledgers.md`, `normal_forms/packaged_demo_catalog.yaml`, `normal_forms/_golden_nfs/`, and `normal_forms/data/`.

### B. Educational Docs & Atlas (`atlas/papers/000_anomalon_cosmos/ANA-005-SMPLX/000_normal_forms/`)
- **Educational Series (`education/` — 11 files):**
  - `education/00-reading-note.md` (corpus reading methodology and source pins)
  - `education/01-claim-discipline-and-five-regimes.md` (5 regimes: Data at rest, Data in motion, Data in representation, Data under observation, Simplicial/cochain/physical substrate)
  - `education/02-classical-relational-normal-forms.md`
  - `education/03-change-boundary-quotient-and-evidence.md`
  - `education/04-observation-authority-and-refusal.md`
  - `education/05-representation-compilation-and-derivation.md`
  - `education/06-simplicial-physical-and-motion-contracts.md`
  - `education/07-studio-ir-and-recorded-evidence.md`
  - `education/08-parity-across-implementations.md`
  - `education/09-contract-register.md`
  - `education/10-wiki-merged.md`
- **Atlas & Ledgers (`atlas/`):** `atlas/atlas.md`, `atlas/atlas_claim_ledger.md`, `atlas/atlas_change_log.md`.

### C. Python Package & Test Suite (`atlas/papers/000_anomalon_cosmos/ANA-005-SMPLX/000_normal_forms/code/`)
- **Packaging & Path Resolution:** `code/python/pyproject.toml`, `code/python/normal_forms/contract_paths.py`, `code/python/replay_bqnf.py`, `code/scripts/http_smoke.py`, `code/python/scripts/installed_smoke.py`. *(Note: inspect `contract_paths.py` vs root `normal_forms/` — currently `contract_paths.py` resolves relative to its package dir rather than repo-root `normal_forms/`!)*
- **Core Modules (`code/python/normal_forms/`):**
  - Golden & Contract Schemas: `_golden_nfs/{normal_form_contract_schema.py, normal_form_definitions.py, normal_form_standard_schema.py}`, `catalog.py`, `catalog_inventory.py`, `contract_model.py`, `nf_contract_parser.py`, `validate_v0.py`, `validate_v1.py`, `migrate_contract.py`, `evaluator.py`, `nf_evaluator.py`, `schema_sql.py`, `schema_totality.py`.
  - Domain Predicates (`domain/`): `relational.py`, `relational_advanced.py`, `relational_extensions.py`, `asrf.py`, `bqnf_fsign.py`, `bqnf_validator.py`, `contract_validation.py`, `contracts.py`, `examples.py`, `fixture_ports.py`, `nf_domain_index.py`, `quantum_forms.py`, `reconciliation.py`, `topology.py`, `tower_forms.py`.
  - BQNF, IR, Composition & ROP: `bqnf_extrema.py`, `bqnf_fixture_loader.py`, `bqnf_repair.py`, `ir_kernel.py`, `ir_lowering.py`, `ir_subsumption.py`, `ir_wiring.py`, `multi_hop_composition.py`, `sales_cochain.py`, `sn_dispatch.py`, `sn_forms.py`, `ai.py`, `db_context.py`, `relational_eval.py`, `rop/{err.py, ok.py, refusal.py, result.py}`, `tower/{golden_corpus.py, grammar.py, parser.py}`.
  - Executable Examples: `observer_freshness_example.py`, `paid_revenue_example.py`, `reconciliation_example.py`, `unverified_certificate_example.py`.
- **Tests (`code/python/tests/` & `code/tests/`):** `test_ai_rag_mcp_pipeline.py`, `test_import_flow.py`, `test_ir_kernel.py`, `test_ir_lowering.py`, `test_ir_subsumption.py`, `test_ir_wiring.py`, `test_lowering_scalar_semantics.py`, `test_multi_hop_composition.py`, `test_normal_forms.py`, `test_quantile_boundaries.py`, `test_relational_properties.py`, `test_streaming_correctness.py`, plus `code/tests/{test_normal_forms.py, test_research_forum.py}`.

### D. Lean 4 Proofs & Read-Only Rust Parity Targets
- **Normal Forms Lean 4 (`atlas/papers/000_anomalon_cosmos/ANA-005-SMPLX/000_normal_forms/lean4/` + `fm/lean/NormalForms/` mirrors):**
  - `lean4/SimplexNf.lean`, `lean4/SimplexNf/BqnfSlice.lean`, `lean4/SimplexNf/ExternalBqnf.lean`, `lean4/SimplexNf/Axioms.lean`
  - `lean4/SnfRetirement/{BqnfSlice.lean, ExternalBqnf.lean, SixNf.lean, SixNfDomains.lean, PassageAndFaceContracts.lean}`
  - `lean4/{NormalFormsCore.lean, FiniteNormalFormObligations.lean, BqnfSignPacket.lean, NormalFormLaws.lean, SwitchingNormalForm.lean}`
- **Read-Only Rust Reference (`code/rust/checks/normal_forms/` & `code/rust/checks/checks_g03/`):**
  - Mirrors `cochain/*`, `composition/*`, `contracts/*`, `domain/*`, `ir/*`, and `tests/*` in Rust (`bqnf_slice.rs`, `bqnf_exactness.rs`, `domain/relational.rs`, etc.). Use this to audit Python/Rust semantic parity.

### E. Normal Forms DAG (`atlas/papers/000_anomalon_cosmos/ANA-005-SMPLX/000_normal_forms/dag/`)
- `dag/derivation_dag.json` (currently BQNF-centered index referencing `12` corpus files)
- `dag/derivations/corpus/{01-classical, 02-change, 03-observation, 04-evidence, 05-derivation, 05-measure, 05-adjunct, 06-representation, 07-physics-cdt, 08-physics-rest, 09-docs, 10-web-overnight}/nodes.json`
- `dag/derivations/bqnf/{fixtures, receipts, counterexamples, lean_signatures.json, obligation_map.json}`

### F. Target Consumer Systems Across Omega Codex & Woland Swarm
- **Simplex Cosmos & AutoP:** `atlas/papers/000_anomalon_cosmos/ANA-005-SMPLX/001_simplex_autop/` and `002_simplex_cosmos/{simplex_cosmos_architecture_ideas.md, simplex_cosmos_data_and_hardware_ideas.md}` (`SmplCache`, `SimplexDB`, `SmplOS`, `smplvx`, `smplsip`, `SC-0`, `ATPU`).
- **Woland Swarm, PFP, Operads, EIS, PCIV, OEOS:** `experiments/anomalon/`, `experiments/pfp/`, `code/rust/protocol/`, `code/rust/runtime/`, `code/rust/core/`.

---

## 2. Required Deliverables (Execute in Order)

### Deliverable 1 — Encyclopedia of Omega Codex Normal Forms (`encyclopedia/`)
Create a structured, source-bound encyclopedia under `atlas/papers/000_anomalon_cosmos/ANA-005-SMPLX/000_normal_forms/encyclopedia/`:
- `encyclopedia/README.md` — Architecture of the 5 regimes, True vs. Extended NF classification criteria, short-name collision map (e.g., `LCNF` shared by `nf.physics.lorentzian_cdt` and `nf.relativistic.lightcone`; `BQNF` vs. BigQuery wording), and reconciliation table of all historical `src.*` wording/status disagreements.
- `encyclopedia/catalog.yaml` — Machine-readable master catalog covering **all 121 contracts** (`id`, `regime`, `family`, `true_vs_extended`, `formal_definition`, `invariants`, `refusal_terminals`, `python_module`, `rust_module`, `lean_theorems`, `dag_nodes`, `status`, `triage_verdict`).
- **Five Regime Volumes** (`encyclopedia/01_data_at_rest.md` .. `encyclopedia/05_simplicial_and_substrate.md`) + `encyclopedia/06_ir_and_composition.md` (covering `WIR`, `NF-IR`, `CPNF`, `TBNF`, `ir_kernel`/`lowering`/`subsumption`/`wiring`):
  - Every single one of the `121` NFs gets a dedicated entry containing: (a) Exact mathematical/structural definition, (b) Anomaly excluded & failure modes, (c) Decision procedure & exactness constraints, (d) Python / Rust / Lean implementation links & gaps, (e) Concrete worked example + countermodel/non-example, and (f) Mandatory 4-part Claim Hygiene summary.

### Deliverable 2 — Complete Python Support & Falsifying Test Suite (`code/python/`)
Audit every Python file in `code/python/normal_forms/` and `code/python/tests/` against the `121` contracts and `code/rust/checks/normal_forms/`:
1. Fix `contract_paths.py` / contract loaders so repo-root `normal_forms/` (`121` YAMLs + `_golden_nfs/` + `data/`) loads cleanly both from repo root and package mode without duplicating contract bytes.
2. Implement missing Python evaluators/validators/canonicalizers for every **kept** NF (`KEEP_CORE` / `MERGE_INTO_*`) that currently lacks executable Python support, strictly adhering to:
   - Exact `int` / `fractions.Fraction` arithmetic (no `float` in canonical paths or hashing).
   - Strict `type(x) is bool` guards (`bool` is a subclass of `int` in Python).
   - Railway-Oriented Programming (`normal_forms.rop.Result` / `TypedRefusal`).
   - Zero swallowed exceptions or silent coercion.
3. Expand `code/python/tests/` with falsifying unit tests, counterexamples, negative controls, and Rust-parity fixture checks for every implemented NF (zero `MagicMock`, zero tautological asserts, each test killable by a concrete code mutation). Run `py -3.12 -m pytest` with an explicit temporary `--basetemp` and record exact counts and results.

### Deliverable 3 — Systems Integration Map (`SYSTEMS_INTEGRATION_MAP.md` & `systems_integration_map.yaml`)
Map every surviving NF to concrete target subsystems and use cases across Omega Codex and the Woland Swarm:
- **Woland Swarm & PFP Runtime:** How `PFNF`, `EQNF`, `GBQNF`, `CPNF`, `TBNF`, `EFNF`, `CertF`, `LLF`, `QANF`, `ASRF`/`ACNF`, `DDANF`, `WIR`, `OBNF`, `AONF`, `RPNF`, `SCNF`, `SERNF`, `APNF`, `PDNF`, `IGNF`, `IRNF`, `LSNF` enforce pre-dispatch blinding, prompt genome canonicalization, refusal receipts, loss ledgers, bounded token/quantifier budgets, and anti-self-certification across Woland seats and `AutoP`.
- **Data, CDC, Query Shapes & Simplex Stack:** How `1NF`–`6NF`/`BCNF`/`EKNF`/`ETNF`/`DKNF`/`NF2`, `SQL-TOTAL`, `SPJA`, `BQNF`, `BQNF-FSIGN`, `RationalQuotient`, `SignSwitching`, `WitnessedDifference` (`WDNF`), and `Observational` NFs power `SmplCache`, `SimplexDB`, `SmplOS` `ObstructionABI`, `smplsip`, and `ATPU` instruction lowering.
- **Physics / Cohomology / Formal Studies:** Where `CDT`/`Regge`/`FermionSign`/`BSSNF`/`MICNF`/`ZFNF`/`HodgeCanonical`/`DHNF` apply vs. where they remain isolated research contracts.
- For each mapping: specify exact target crate/module (`code/rust/...`, `experiments/...`, `atlas/papers/000_anomalon_cosmos/ANA-005-SMPLX/...`), input/output IR, enforcement boundary, and whether Rust parity already exists or needs porting.

### Deliverable 4 — Useless, Redundant, or Contradictory NF Triage (`USELESS_AND_REDUNDANT_NFS.md` & `useless_and_redundant_nfs.yaml`)
Classify all **121** unique contracts (+ the duplicate `bqnf/bqnf_fsign_contract.yaml`) into exactly one disposition:
- `KEEP_CORE` — Load-bearing for Omega Codex systems, Woland Swarm, IRs, or classical relational foundations.
- `MERGE_INTO_<target_id>` — Overlaps substantially with another NF (e.g., duplicate `bqnf/bqnf_fsign_contract.yaml`, overlapping `evidence.loss_ledger` vs `ddc.loss_ledger`, overlapping `change.bqnf_fsp` vs `physics.bqnf_fsign`, `mssn.bqnf` vs `change.bqnf`, `epistemic.efnf` vs `security.efnf`, `experimental.7nf` / `gauge` / `quantum_observer_ontology`).
- `ARCHIVE_RESEARCH_ONLY` — Domain-specific physics/CDT/quantum study contracts (`nf.physics.*`, etc.) that should stay isolated in research appendices rather than cluttering core systems/IR pipelines.
- `DELETE_CANDIDATE` — Dead aliases (e.g., `nf.cohomology.acnf`), vacuous prose-only stubs with no distinct invariant, or misleading/incoherent drafts (`LCNF` collision, ungrounded placeholders).
Include for every non-`KEEP_CORE` entry: exact reason, overlapping/replacing NF ID, live code/DAG/test references that would break if deleted naively, and exact migration checklist before deletion.

### Deliverable 5 — Upgraded Normal Forms DAG & IR Research Guidance Tool (`dag/`)
Upgrade `atlas/papers/000_anomalon_cosmos/ANA-005-SMPLX/000_normal_forms/dag/derivation_dag.json`, `dag/derivations/corpus/*`, and `atlas/atlas_claim_ledger.md`:
1. **Path & Census Modernization:**
   - Replace stale `atlas/archive/` references with `education/`.
   - Index all newly consolidated Lean 4 files in `lean4/` (`SnfRetirement/*`, `NormalFormsCore.lean`, `FiniteNormalFormObligations.lean`, `BqnfSignPacket.lean`, `NormalFormLaws.lean`, `SwitchingNormalForm.lean`).
   - Expand coverage from the 2026-11-15 `112`-contract census to all `121` contracts in `root_normal_forms_index.yaml`, updating statuses only where verified Lean theorems, Rust tests, or Python tests actually discharge/test the exact stated claim.
2. **IR Research Tool Extensions (New Schema Fields & `dag/RESEARCH_TOOL_GUIDE.md`):**
   Extend the DAG nodes/edges with structured research-navigation metadata so agents and researchers can query the DAG to design **new Normal Forms for Intermediate Representations (IRs) of all kinds**:
   - `ir_target_family`: e.g., `proof_obligation_ir`, `swarm_execution_ir`, `prompt_operad_ir`, `data_cdc_query_ir`, `cochain_algebraic_ir`, `os_transport_abi_ir`, `hardware_atpu_ir`.
   - `nf_design_pattern`: canonicalization vs. quotient-obstruction vs. fibration/transport vs. refusal-ledger vs. resource-bound.
   - `subsumption_edges` & `composition_compatibility`: which NFs compose cleanly, where local-green/global-red gluing defects occur, and which lowerings require explicit loss ledgers.
   - `omega_system_consumers` & `woland_swarm_use_cases`: concrete problems in Omega Codex and Woland Swarm solved by this NF.
   - `open_ir_gaps` & `next_nf_proposals`: explicit blueprint entries for **missing** IR Normal Forms needed next (e.g., Woland Swarm Trace/Replay IR NF, Operadic Wiring / Proof-Carrying Prompt IR NF, Multi-Hop CDC/Query-Shape Cache IR NF, `ObstructionABI` / `SC-0` Cross-Layer Transport IR NF, Exact Rational Solver Certificate IR NF, and ATPU Dataflow Lowering IR NF), each with proposed invariants, failure terminals, falsifying tests, and Lean obligation skeletons.
   - Provide a small query/validation script in `code/python/` (plus tests) that validates DAG acyclicity, schema integrity, ledger concordance, and supports querying by IR family, system consumer, gap priority, and `holds_on` terms.

---

## 3. Execution & Verification Protocol (Do Not Skip)
1. Audit every file on disk before editing; never guess symbol names or test results.
2. Run `py -3.12 -m pytest` (with explicit `--basetemp`) across `code/python/tests` and `code/tests` after all Python edits.
3. Run `lake build` in `atlas/papers/000_anomalon_cosmos/ANA-005-SMPLX/000_normal_forms/lean4/` (and `lake build SnfRetirement` at repo root if mirrored files changed) with zero `sorry` and zero custom axioms.
4. Run `cargo test --offline --manifest-path code/rust/Cargo.toml -p normal_forms` (read-only check) to verify Python/Rust parity.
5. Verify DAG acyclicity, `atlas_claim_ledger.md` 1-to-1 concordance, and Claim Hygiene lint across all newly authored `.md` / `.yaml` / `.json` files.
6. Emit a machine-readable `verification_receipt.json` (`AuthorityEffect: None`) summarizing exact commands, exit codes, counts, and open obligations.
````

---

## PART II — Modular Subprompts (For Phased Execution or Subagent Dispatch)

### Subprompt 1 — Full Inventory, `education/` Reading & `src.*` Reconciliation
Focus: Read `normal_forms/root_normal_forms_index.yaml`, all 11 files in `education/`, `atlas/atlas.md`, `atlas/atlas_claim_ledger.md`, and `atlas/atlas_change_log.md`. Reconcile the old `112`-contract census against the live `121` contracts, resolve every `src.*` discrepancy (wiki vs. contract wording, missing test cites, `LCNF` / `BQNF` naming collisions, duplicate `bqnf/bqnf_fsign_contract.yaml`), and produce `encyclopedia/README.md`, `encyclopedia/catalog.yaml`, and the six regime/IR volumes (`encyclopedia/01_data_at_rest.md` .. `06_ir_and_composition.md`).

### Subprompt 2 — Python Codebase Audit, Gap-Filling & Falsifying Test Suite
Focus: Inspect every module under `code/python/normal_forms/` and `code/python/tests/` alongside read-only `code/rust/checks/normal_forms/`. Fix `contract_paths.py` resolution to root `normal_forms/`, implement missing exact-arithmetic (`int` / `Fraction`, strict `bool`, ROP `Result`) evaluators and canonicalizers for all kept NFs, eliminate any float leakage in decision paths, and write mutation-killable falsifying tests and Rust-parity fixture tests.

### Subprompt 3 — Omega Codex & Woland Swarm Integration + Deletion Triage
Focus: Cross-reference every surviving NF against `code/rust/`, `experiments/anomalon/`, `experiments/pfp/`, `atlas/papers/000_anomalon_cosmos/ANA-005-SMPLX/001_simplex_autop/`, and `002_simplex_cosmos/`. Author `SYSTEMS_INTEGRATION_MAP.md` + `.yaml` (concrete enforcement hooks and IR boundaries) and `USELESS_AND_REDUNDANT_NFS.md` + `.yaml` (121-row triage into `KEEP_CORE`, `MERGE_INTO_*`, `ARCHIVE_RESEARCH_ONLY`, `DELETE_CANDIDATE` with dependency impact checks; do not delete source contracts yet).

### Subprompt 4 — Lean 4 Alignment (`lean4/` & `fm/lean/NormalForms/`)
Focus: Verify all `14` Lean files in `atlas/papers/000_anomalon_cosmos/ANA-005-SMPLX/000_normal_forms/lean4/` (`SimplexNf/*`, `SnfRetirement/*`, `NormalFormsCore.lean`, `FiniteNormalFormObligations.lean`, `BqnfSignPacket.lean`, `NormalFormLaws.lean`, `SwitchingNormalForm.lean`) and their `fm/lean/NormalForms/` mirrors elaborate cleanly with zero `sorry` and core axioms only (`propext`, `Quot.sound`), and map exact Lean theorem names to DAG obligations without overclaiming discharge.

### Subprompt 5 — DAG Upgrade into an IR-Design Research Tool
Focus: Update `dag/derivation_dag.json`, `dag/derivations/corpus/*`, and `atlas/atlas_claim_ledger.md` to fix retired `atlas/archive/` paths, cover all `121` contracts, add `ir_target_family`, `nf_design_pattern`, `subsumption_edges`, `omega_system_consumers`, `woland_swarm_use_cases`, `open_ir_gaps`, and `next_nf_proposals`, write `dag/RESEARCH_TOOL_GUIDE.md`, and add Python validation + query tooling with tests so future Omega Codex and Woland Swarm agents can systematically derive, compose, and verify new IR Normal Forms.
