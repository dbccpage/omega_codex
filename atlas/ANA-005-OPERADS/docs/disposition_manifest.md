# Disposition Manifest — ANA-005 Operad Consolidation

**Rule applied to every file:** destination in this docs folder, or the
reason it was dropped, or the reason it is retained in place with its
removal blocker named.

## Landing record (2027-01-01, connector-only route — FINAL)

This package was authored under an execution-risk fence on the local
clone (B-EXEC: no git, code execution, or file moves on the clone were
permitted in the authoring pass; three later clone-processing
dispatches were stopped by fresh flag instances). Jeremy chose the
**connector-only route** (2027-01-01 19:02 EST): all landing reads and
writes went through the GitHub connector; the clone was never
processed; **no repo code was run** — in particular
`omega_operads_contracts.py` was **NOT executed**; its execution is an
open, route-fenced check, and no predicted output anywhere in this
package is a receipt.

- Landing base: main `a82897954b393a456462ea06994a6fe80d872111`.
- Destination before landing (verified by connector listing):
  `atlas/ANA-005-OPERADS/docs/` held only
  `operads_master_dictionary.md` (14,776 B) and
  `omega_operads_contracts.py` (16,351 B) — both retained as-is.
- Open-PR collision check at landing: one open PR, #2009 ("Eis,
  prompts, and operads reorg", head `64c74426…`, 952 changed files) —
  **zero** changed files under `omega_engine_operads/`,
  `experiments/omega_engine/operads/`, or `atlas/ANA-005-OPERADS/`.
  No collision.
- **Every deletion below was preceded by a per-file dependency
  re-check at current main** (connector code search: imports,
  references, manifest/registry entries, doc links). The re-check
  overturned authoring-pass expectations in four places — Moscow code
  and tests read `contracts/implementation_sources_v1.json`,
  `contracts/implementation_binding_v1.json`, and
  `documentation/architecture_class_inventory.json` at exact paths,
  and `omega_engine/moscow/operads/skill_operad/yaml` is a **symlink**
  to `omega_engine_operads/skill_operad/yaml` — and those files were
  kept. Deletions were executed only where the re-check cleared.
- **Removals executed at landing: 23 files** (documentation 20,
  contracts 1, registry 2; yaml 0, migration 0). Per-file record in
  the tree sections below, as amended by this landing.
- **Migration resolution (explicit):**
  `omega_engine_operads/migration/migration_manifest_v3.json` is
  **RETAINED AS FIXTURE** — it is the only byte-level record of that
  consolidation. Not deleted, not silently kept: retained by decision,
  recorded here and in the PR body.

**Credit/attribution/license files: none exist in any of the 13 scoped
trees** (census across all listings + connector search). Nothing was
held on that ground because there was nothing to hold; the repo-root
`LICENSE` is outside scope and untouched.

**Retained in the destination (already present, kept as-is):**
`docs/operads_master_dictionary.md` (14,776 B at the destination
reference) — vocabulary of record; `docs/omega_operads_contracts.py`
(16,351 B) — custody record of the 10 Rust module contracts, evidence
ceiling LocalReplay, **not** a checker (see synthesis). New in this
pass: `operad_consolidation_synthesis.md`,
`operad_system_specification.md`, `operad_walk_prompt.md`,
`nano_walk_plan.md`, this manifest.

## Tree 1 — `experiments/omega_engine/operads/` @ `4ed9922a` — 166 files

Coverage: synthesis §Workflow, §Counterexamples (charpoly, Hamiltonian,
model_control runs are cited evidence). Pattern per run directory
(23 runs): `run.json` (full run record), `run.sha256`, `ledger.sqlite3`
(23 × 20,480 B, **uninspected — B-SQLite**), `calls/*.request.json` /
`*.response.json`, gated runs add `host_checks.json` and per-call check
files (`*.charpoly_check.json` ×6, `*.matrix_check.json` ×8,
`host_matrix.json` ×1, `panel_artifact.json` ×2). Subtrees:
`00_self_critique` 7, `charpoly_pilot/{00_checked 10, 01_ungated 9}`,
`hamiltonian_pilot/{00 10, 01 5, 02 10, 03 8, 04 5, 05 7, 06 7, 07 5}`,
`hamiltonian_large_model/{00 10, 01 5, 02 5}`, `length_control` 5,
`model_control_20261110` 3, `model_control_repaired_20261110` 5,
`pilot_20261110/{direct 5, rational_blind_panel_v1 9,
rational_fixed_panel_v1 6, rational_visible_panel_v1 9, self_critique 7}`,
`section_control` 14.
**Disposition: RETAINED IN PLACE — removal blocked.** Blockers:
**B-HOLD** — the ANA-005-folder paper (§6) states Tree 1 receipts are
HELD and no Tree 1 file is deletion-eligible in this pass (open
decision 1 for Jeremy); B-SQLite (23 ledgers uninspected). Most
valuable artifacts if a later pass prunes: the two `host_matrix.json` /
`host_checks.json` checker records and `model_control*` run pair
(failure + repair), recommended as fixtures.

## Tree 2 — `omega_engine_operads/documentation/` @ `54c21ca0` — 24 files

All 24 covered by synthesis §Workflow/§Counterexamples.
**Landing outcome (re-check at main `a8289795…`): 20 DELETED, 4 KEPT.**

Deleted (re-check cleared; remaining references were only among the
deleted set itself or in retained historical receipts, which cite —
they do not consume):
`architecture_review_repairs.md`, `architecture_upgrade_migration.md`,
`architecture_upgrade_validation.md`,
`claim_hygiene_anthropic_pilot.md`, `claim_hygiene_pilot_v2.md`,
`claim_hygiene_json_rerun.md`, `claim_hygiene_retained_completion.md`,
`intelligence_migration_v1.md` (references are historical receipts
naming the predecessor path
`omega_engine_workflows_agents_skills/documentation/…`),
`prompt_hierarchy_invariants.md`, `python_quality_inventory.md`,
`receipt_delivery.md`, `source_contract_experiment_v1.md`,
`trace_persistence_contract.md`, `typed_workflow_planning.md`,
`typed_workflow_v1.md`,
`audits/2026-11-02-host-assets.json`,
`audits/2026-11-02-normal-forms-inventory.json` (cited by pin in
`dag/derivations/architecture_review/2026-11-13/evidence/
json_schema_identity/consumer_receipt.json` — an evidence citation;
the pinned blob remains in git history),
`audits/2026-11-02-normal-forms-review.md`,
`audits/2026-11-02-operad-ownership-review.md`,
`audits/estate_consolidation_repair_20261103.md`.

Kept, with blockers found at landing:
- `host_instructions.md`, `host_sources.md` — B-DEP: editable source
  for generated host views (`GEMINI.md`, host `AGENTS.md`); generators
  not re-pointed.
- `architecture_class_inventory.json` — **B-DEP (found at landing, not
  in the authoring census):** read at its exact path by
  `omega_engine/moscow/operads/infrastructure/
  generate_architecture_inventory.py` (its `--check` compares the
  checked-in file against the generator) and by Moscow tests
  `tests/architecture/test_class_and_result_contracts.py` and
  `tests/unit/test_moscow_operads_challenger_regressions.py`.
- `typed_canonical_contracts_v1.md` — **B-DEP (doc links):** linked as
  the "typed guidance guide" from `woland-digests/SKILL.md` in three
  retained copies (`.claude/skills/`, `.agents/skills/`,
  `omega_engine_operads/skills/`).

## Tree 3 — `omega_engine_operads/contracts/` @ `54c21ca0` — 3 files

**Landing outcome: 1 DELETED, 2 KEPT — the authoring expectation for
this tree was overturned by the re-check.**

- `package_publication_v2.json` (four-host skill receipt) —
  **DELETED**: sole reference at current main was
  `documentation/architecture_upgrade_validation.md`, itself deleted
  in this landing; no code or test consumer found.
- `implementation_sources_v1.json` (44,031 B; generated source
  manifest) — **KEPT, B-DEP (found at landing):** read at its exact
  path by `omega_engine/moscow/operads/infrastructure/
  file_implementation_sources.py` (`read_confined`) and by
  `tests/unit/test_implementation_source_manifest.py`
  (`test_active_manifest_matches_owning_generator` compares the
  checked-in manifest against its generator,
  `infrastructure/generate_implementation_source_manifest.py`, which
  writes this exact path). The authoring-pass label "first deletion
  candidate" is **withdrawn**: generated ≠ unreferenced.
- `implementation_binding_v1.json` (5,908 B; anti-skill evaluation
  receipt + scope-falsifier spec, `runtime_enforcement: false`) —
  **KEPT, B-DEP (found at landing):** read/written at its exact path
  by `omega_engine/moscow/operads/infrastructure/
  regenerate_typed_packages.py` and read by
  `tests/unit/test_typed_package_refresh.py` and
  `tests/unit/test_implementation_source_manifest.py`.

## Tree 4 — `omega_engine_operads/migration/` @ `54c21ca0` — 1 file

`migration_manifest_v3.json` — 41 goo-* → successor skill entries with
blob SHA-256, byte counts, 3-host agreement, `authority_ceiling: None`,
`residual_status: unknown`. Covered in spec §Concept disposition
(merged). **RETAINED AS FIXTURE — explicit landing resolution** (see
Landing record): it is the only byte-level record of that
consolidation. (Its name is also referenced by Moscow migration code,
`omega_engine/moscow/operads/migration/refresh_migration_manifest.py`
and `skill_migrator.py`, for the Moscow-side manifest of the same
name — a further reason not to delete on doubt.)

## Tree 5 — `omega_engine_operads/receipts/` @ `54c21ca0` — ≈1,150 files

Counts by subdir (manual tally of recursive listings; ± a few %):
top-level loose 58 (+ hidden `.gitattributes`, 217 B),
`oewas002_20261010/` 91, `oewas007_20261010/` ≈330,
`oewas009_20261011/` ≈193, `typed_contract_audit_20261010/` 38,
`typed_contracts_20261010/` ≈136, `typed_planning_v1/` 18, `v2/` 68,
`v3/` ≈212, `v4/` ≈123, `v5/` 8, `typed_workflow_20261010/` 47,
`unique_yaml_20261010/` 25. Roles are name-encoded (command custody,
red/green/mutation logs, receipt/report/verification JSON, SHA256SUMS,
novella/prompt/review, `budget.sqlite` in typed_planning live dirs —
**uninspected, B-SQLite**).
**Disposition: RETAINED IN PLACE — removal blocked.** Blockers:
**B-COUNT** — the deepest `oewas007/planning_default_ic/` snapshot
leaves were sampled, not exhaustively counted, so no exact deletion
count can be certified; B-SQLite. The mutation/recovery evidence these
files carry is cited throughout the synthesis; git history plus these
receipts are the audit trail, and the receipts' own discipline
(never overwrite a failure) is adopted by this consolidation.

## Tree 6 — `omega_engine_operads/data/` @ `be71ab77` — 4 files

`pilots/pilot035/{task.json, tao.yaml, tao.binding.yaml,
answer.schema.json}` — covered in synthesis (Tao S6 finite task,
immune-fence binding to 2 antibody IDs).
**Disposition: RETAINED IN PLACE — B-DEP:**
`omega_engine_woland/infrastructure/pilot035_check.py` consumes the
tree; the two bound antibody IDs are defined in `omega_engine_eis/`.
Open decision 2 for Jeremy (migrate consumers or permanent fixture
home).

## Tree 7 — `omega_engine_operads/catalog/` @ `be71ab77` — 60 files

`claim_hygiene_pilot_v1.json`, `claim_hygiene_pilot_v2.json`;
`contracts/v1/` root (15): `ddc_code_repair_{c,e,i,m,r,t}.json`,
`glossa_{code,prose,merge,replacements,report}.json`,
`scope_falsifier_fixtures.json`, `typed_capability.schema.json`,
`woland_claim_audit.json`, `woland_scope_falsifier.json`;
`contracts/v1/instructions/` (18: 16 `woland-*.md` lesson bodies +
`woland_claim_audit.md`, `woland_scope_falsifier.md`);
`contracts/v1/lessons/` (16, slugs: assigned-outcome-rule,
check-sensitivity-pattern, fixture-transport-block-then-later-seat-
blocked, free-information-pattern, input-coercion-antibody,
native-gate-unavailable-then-native-gates-fail, parser-work-antibody,
parser-work-antipattern, proof-premise-rule, proof-scope-rule,
provider-http-400-then-native-gates-fail, scoped-reuse-pattern,
silent-coercion-antipattern, stale-task-antibody,
strict-input-pattern, typed-answer-rule);
`contracts/v1/prompts/` (3: `current_task_guard_review.md`,
`exact_parser_review.md`, `typed_input_review.md`);
`operands/v1/` (6: `README.md`, `woland/{claim_hygiene,
checker_receipt_required, critic_json_only, fixture_never_authorizes}.md`,
`woland/migration_inventory.json`).
**Disposition: RETAINED IN PLACE — B-DEP (strongest in the
package).** Live consumers: `omega_engine/moscow/operads/`
(`typed_capabilities_v1_support.py`, `woland_operand_source.py`,
`ddc_code_repair.py`, `claim_hygiene_family.py`,
`woland_candidate_plan_support.py` + tests), Rust
`omega_woland/src/instruction_plan.rs`,
`omega_symbol_game/src/woland_live_admission.rs` (+ its ANA-004 copy),
Woland runtime and tests. Under the spec, `typed_capability.schema.json`
becomes the one wire schema and the lessons become the Woland layer's
antibody set — they move only with their consumers.

## Tree 8 — `omega_engine_operads/governance/` @ `be71ab77` — 1 file

`instruction_admission/v1/README.md` — the human-signed admission spec
(schema `oewas.woland.instruction_admission.v0.1`), adopted by the
spec §Core as the terms mechanism.
**Disposition: RETAINED IN PLACE — B-DEP:** consumed by schema
name across `omega_engine/moscow/operads/application/
{woland_instruction_admission, verified_instruction_admission_v01,
typed_contract_instruction_admission_v1, …}.py`,
`omega_engine_woland/infrastructure/`, and
`omega_engine/crates_rs/omega_symbol_game/src/woland_host.rs`. This
file is a governing spec, not a consolidation candidate for deletion;
the destination spec references it in place.

## Tree 9 — `omega_engine_operads/manifests/` @ `be71ab77` — 3 files

`host_discovery_version.txt` (`0.0.0-a00`),
`skill_budget_baseline.json` (shrink-only budget baseline, 7 recorded
breaches), `woland_engineering_v1.json` (legacy Woland projection
manifest, `canonical_cutover: false`).
**Disposition: RETAINED IN PLACE — B-DEP:** each has exactly
one named live test consumer (`test_canonical_skill_source.py`;
`atlas/ANA-311-MAJORANA/code/test_skill_budget_census.py`;
`test_legacy_woland_projection.py`). Migration step 3 of the spec
re-points those tests at destination copies; only then do the
originals become eligible.

## Tree 10 — `omega_engine_operads/skill_operad/_docs/` @ `be71ab77` — 2 files

`OWNERSHIP.md`, `SEMANTICS_MAP.md` — the corpus's own correct framing
(coloured non-symmetric multicategory) and its 8 "Honest limits"; the
master dictionary is built from them and the spec adopts them.
**Disposition: covered by dictionary + synthesis; RETAINED IN PLACE.**
Highest-value prose in the estate; if a later prune keeps
only two source artifacts, these are the two.

## Tree 11 — `omega_engine_operads/skill_operad/yaml/` @ `be71ab77` — 13 files

`budget_exceptions.yaml`, `op_inventory.yaml`,
`operad_data_type.yaml` (schema twin of all Tree-13 JSON),
`polarity_pairs.yaml`, `routes.yaml`, `rules_registry.yaml`,
`script_executors.yaml`, `operad_types/01_capabilities_and_lifecycle.yaml`,
`02_colours_and_wires.yaml`, `03_operations.yaml`,
`04_signature_families.yaml`, `05_operands.yaml`,
`06_immune_and_negative.yaml`. Drift against JSON recorded in
synthesis §Duplicates (residual vocabularies, Open/Closed colours,
`--contractive` mismatch) — under the spec, YAML becomes a generated
view of the JSON canonical forms.
**Disposition: RETAINED IN PLACE — B-DEP, strengthened at landing.
0 deleted.** The authoring-pass expectation ("deletion-eligible after
B-EXEC except `operad_data_type.yaml`") is **withdrawn** on
current-main evidence:
- `omega_engine/moscow/operads/skill_operad/yaml` is a **symlink**
  (`bed6cf2e…`) whose target is this tree
  (`../../../../omega_engine_operads/skill_operad/yaml`) — the whole
  tree is live through Moscow's own skill_operad package.
- Exact-path loads in retained code:
  `omega_engine/moscow/operads/infrastructure/
  capability_catalog_compiler_support.py` sets
  `INVENTORY_PATH = omega_engine_operads/skill_operad/yaml/op_inventory.yaml`
  and `SCRIPT_EXECUTORS_PATH = …/script_executors.yaml`;
  `skill_compiler/op_inventory_support.py` (Moscow) sets the same
  `INVENTORY_PATH`; `omega_engine_operations/use_cases/cicd/
  pr_fast_gate.py` + its test check `op_inventory.yaml` in CI.
- `rules_registry.yaml` is the machine-readable rule register named at
  its exact path by the rule-gate documentation in four host roots,
  and the four hosts' `hooks/hooks.json` are generated from it.
- `operad_types/*.yaml` are the registry gated by Moscow's
  `skill_compiler/operad_type_registry.py` ("fails when a source
  drifts from what is recorded here") and its unit test; Rust canon
  `types.rs` docs direct editors to these sources.
- `budget_exceptions.yaml` is named at its exact path in Moscow's
  declared-vs-actual gate script
  (`skills/declared-vs-actual-gate/scripts/check_declared_programs.py`).
- `routes.yaml` is a declared data source (exact path) for
  `operad_types/04_signature_families.yaml` and is cited by live
  skills; `polarity_pairs.yaml` likewise is a data source for
  `04_signature_families.yaml`. Kept with the tree.
- `operad_data_type.yaml` — B-DEP via catalog (as in the authoring
  pass): governs document *shape* until the schema is re-homed.

## Tree 12 — `omega_engine_operads/registry/` @ `649a1cb4` — 16 files

**Landing outcome: 2 DELETED, 14 KEPT.**

Deleted (zero references at current main — basename and exact-path
searches both empty; unreferenced templates):
- `antigravity-governed-profile.template.json`
- `claude-desktop-mcp-audit.template.json`

Kept, with reasons from the landing re-check:
- `aliases.yaml`, `providers.yaml`, `capabilities.yaml`,
  `lifecycle.yaml`, `roles.yaml` — **B-DEP:** each is named at its
  exact path in Moscow's declared-vs-actual gate script
  (`skills/declared-vs-actual-gate/scripts/
  check_declared_programs.py`, declared-program entries for
  `auto-review-skills`). `roles.yaml` is additionally loaded at its
  exact path by `infrastructure/capability_catalog_compiler_support.py`
  (`ROLES_PATH`) and by
  `omega_engine_operations/use_cases/packaging/
  agent_skill_manifest_audit.py` (+ its test). `lifecycle.yaml` is
  additionally a declared data source for
  `skill_operad/yaml/operad_types/01_capabilities_and_lifecycle.yaml`.
  (`roles.yaml` still *merges into* `agent_capability_slices.json`
  under the spec — a design statement, not a deletion clearance.)
- `compatibility-epoch.yaml` — cited by the host audit scripts
  (`skills_audit.py`, host-parity checker), by ANA-001-OEOS audit
  docs, and by `atlas/ANA-311-MAJORANA/code/
  test_was_oeos_architecture_boundaries.py`. Kept on doubt.
- `operand-registry-source.md` — kept: it is the canonical-source
  declaration for Tree 13's `operand_registry.json`, cited by the
  synthesis §Duplicates as the governing-source record.
- `rule-authority-nonminting.md`, `rule-claims-nonclaims.md`,
  `rule-core-composition.md`, `rule-git-publisher-boundary.md`,
  `rule-paths-discovery-and-runtime.md`,
  `skills-discovery-root.md`, `workflows-discovery-root.md` —
  governance prose adopted by reference in the spec, cited by ID
  (e.g. AGT-AUTH-0002 in `rule-authority-nonminting.md`); kept per
  the keep-on-doubt fence for this class. (`trace_persistence_contract.md`
  also names this registry area as the canonical home of
  `FileOperadRegistry` artifacts.)

## Tree 13 — `omega_engine_operads/skill_operad/json/` @ `9c360680` — 9 files

`agent_capability_slices.json`, `anti_skill_catalog.v1.json`,
`capability_catalog.v1.json` (328,898 B; head not readable with the
allowed read tools — structure taken from its schema twin and labelled
as such in the census), `composition_matrix.json` (empty compositions;
retained as the decisive negative evidence for the associativity
obligation), `episode_sink_baseline.json`, `evidence_trace.json`
(diagnostic only, by its own fence), `operad_signature.json` (the 10
colours + signature), `operand_registry.json` (canonical, per Tree-12's
`operand-registry-source.md`), `prompt_family_operads.json`.
**Disposition: covered; RETAINED IN PLACE.** Under the spec
these are canonical sources the system is built *from*; consolidation
here means the spec + dictionary govern them, not that they are
deleted. `composition_matrix.json` and `operad_signature.json` are
named retained fixtures.

## Totals (final, landing branch)

| | Count |
|---|---|
| Reviewed (inventoried; read or structure-read) | ≈1,452 (receipts ≈1,150 of it, B-COUNT fence) |
| Retained in destination docs | 2 pre-existing + 5 new documents |
| **Removed at landing (connector route, re-check-cleared)** | **23** (documentation 20, contracts 1, registry 2) |
| Retained in place with named blockers | all remaining scoped files (≈1,429, receipts count fenced) |
| Still present in scope | everything except the 23 removed files |
| Credit/license files held | none exist in scope (0) |
| Checks still open | `omega_operads_contracts.py` execution (NOT RUN — route-fenced); Lean builds of the three uploads; SQLite inspection; receipts exact count; B-DEP consumer migration (contracts ×2, architecture inventory, yaml tree, catalog/manifests/data/governance); Nano loader generalization + preview/offline |
