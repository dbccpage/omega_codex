# Applications Crosswalk — Side Quest Sprints

AuthorityEffect: None
Date: 2027-01-01 (America/New_York)
Branch: `arlo/oe-side-quest`
Base pin: `2125cb2783e562b991592b7f721e6e21c87db5fc` (main, "DAG Sprint 3: Plan v3 — projection (#2028)")
Merge order: this PR merges **after** the crates_rs exhaustion PR (`arlo/oe-crates-rs-exhaust` @ `d47707aec`).
Update (corrective pass, §7): the exhaustion PR has merged (PR #2033, squash `3d9a42fd2`), and this branch now carries a merge of main @ `3e09b193f` on top of the `2125cb27` base; the correction commits described in §7 sit between the original six commits and that merge.

This is a living record of tonight's Side Quest moves, connections, and residuals — not a completion certificate.

---

## 1. Applications move: `omega_engine_applications/` → `apps/`

Executed as pure renames (commit `24267f8d4`, 1,327 files, 0 insertions/deletions). No collisions: `apps/` held only `README.md`, which is kept. `omega_engine_applications/` no longer exists.

| Old | New | Files |
|---|---|---|
| `omega_engine_applications/__init__.py` | `apps/__init__.py` | 1 |
| `omega_engine_applications/anomalon_web/` | `apps/anomalon_web/` | (tree) |
| `omega_engine_applications/omega_codex_apps/` | `apps/omega_codex_apps/` | (tree) |
| `omega_engine_applications/prompt_workbench_bench/` | `apps/prompt_workbench_bench/` | (tree) |
| `omega_engine_applications/tests/` | `apps/tests/` | (tree) |
| `omega_engine_applications/wdp_products/` | `apps/wdp_products/` | (tree) |
| **Total** | | **1,327** |

### Reference rewiring (commit `657ea85b7`)

932 references rewritten (`omega_engine_applications/` → `apps/`, `omega_engine_applications.` → `apps.`) in 253 files: apps/ 230 files, omega_engine/ 12, omega_engine_operations/ 4, .agents/ 2, atlas/ANA-005-OPERADS/ 2, src/ 1, root AGENTS.md 1, plus 6 placeholder-rooted forms (`<repo_root>/…`, `<tmp>/…`, `./…`) in 4 apps files rewritten as root-relative segment replacements.

**Coverage (honest):** swept trees are the sparse-materialized ones — `apps/`, `omega_engine/`, `omega_engine_operations/`, `.agents/` (excluding `rules/`, per instruction), `src/`, `atlas/ANA-005-OPERADS/`, and root files (`AGENTS.md`, `CLAUDE.md`, `README.md`, `lakefile.toml`). NOT swept: the rest of `atlas/`, `dag/`, `experiments/`, `fm/`, and any other unmaterialized tree. References there remain D-pass debt (see §6).

**Historical — NOT rewritten (21 references in 12 files):** receipts/evidence/historical records keep their pinned paths:

- `apps/omega_codex_apps/codex_search/discovery/receipts/` — 6 receipt JSONs (7 refs)
- `apps/prompt_workbench_bench/evidence/v6/implementation-used/prepare.py` (1)
- `apps/prompt_workbench_bench/historical/deletion-records.json` (1)
- `omega_engine_operations/evidence/finite_cochain_v8/freeze.json` (1)
- `omega_engine_operations/tests/cicd/test_pr_fast_gate_historical_roots.py` (2 — a test whose subject is frozen historical roots; rewriting would defeat it)
- `omega_engine_operations/tests/fixtures/wdp_action_host/evidence/verification.json` (4)
- `omega_engine/moscow/operads/receipts/oewas007_20261010/…/epic_oe_oeapps_001_diagnostic_receipt_presentation_plan.md` (3)

---

## 2. `.agents` deletions (commit `d409474e5`)

Deleted per Jeremy 2027-01-01 ("I have these built into my code already"): `.agents/patterns/` (218 files) and `.agents/memory/` (1 file, `MEMORY.md`) — 219 files total. `.agents/rules/` was ignored entirely: not modified, not censused, references to it not repaired.

### Severed-by-design references into the deleted trees

26 reference lines in 14 files, all into `.agents/patterns/` (zero references into `.agents/memory/` were found anywhere in `omega_engine_operations/` or the `.agents` surface). These are **not** repaired to a new home — the content now lives in Jeremy's code, not in a repo tree:

| Source file | Lines | Form |
|---|---|---|
| `.agents/skills/auto-anti-pattern-lint/SKILL.md` | 38 | `--catalog .agents/patterns` (command flag) |
| `.agents/skills/auto-code-anti-pattern-hunter/SKILL.md` | 21, 34 | `.agents/patterns/` prose + relative link |
| `.agents/skills/auto-learn/SKILL.md` | 30 | `.agents/patterns` in a source list |
| `.agents/skills/techne-code-python-anti-patterns/SKILL.md` | 26, 27 | relative `../../patterns/helpful/python/…` links |
| `.agents/skills/techne-code-rust-anti-patterns/SKILL.md` | 22–25 | relative `../../patterns/helpful/rust/…` links |
| `.agents/skills/techne-code-rust-code-reviewer/SKILL.md` | 84, 85 | relative `../../patterns/…` links |
| `.agents/skills/techne-code-sql-anti-patterns/SKILL.md` | 26, 27 | relative `../../patterns/helpful/sql/…` links |
| `.agents/skills/techne-documentation-manager/references/rules_index.md` | 116–120 | `../../../../.agents/patterns/…` links (AP/HP pairs 020–024) |
| `.agents/skills/techne-documentation-manager/references/rule_details/architecture/rl_clean_architecture_and_subsystem_governance_01.md` | 99 | "Pattern estate" note |
| `.agents/skills/techne-documentation-manager/references/rule_details/architecture/rl_domain_driven_design_and_package_purity_01.md` | 44 | "Pattern estate" note |
| `.agents/skills/techne-documentation-manager/references/rule_details/architecture/rl_multi_source_intelligence_metabolism_01.md` | 28 | routing note |
| `.agents/skills/techne-documentation-manager/references/rule_details/engineering/rl_python_contracts_and_runtime_invariants_01.md` | 29, 55 | "Pattern estate" notes |
| `.agents/skills/techne-documentation-manager/references/rule_details/engineering/rl_python_engineering_standards_01.md` | 53 | "Pattern estate" note |
| `.agents/skills/techne-documentation-manager/references/rule_details/engineering/rl_rust_engineering_standards_01.md` | 36 | "Pattern estate" note |

---

## 3. Connectivity: `omega_engine_operations/` ↔ `.agents/`

Census scope: text files (py/md/toml/yaml/txt/cfg/sh/html/xml/csv) in both trees, `.agents/rules/` excluded entirely, deleted trees handled in §2. States: **resolved** (target exists), **repaired** (broken, unambiguous target, fixed this run), **ambiguous** (broken, no unambiguous repair — listed, untouched), **historical** (inside receipts/evidence — frozen, untouched).

### 3a. operations → .agents (145 references)

| State | Count |
|---|---|
| resolved | 61 |
| ambiguous (broken, listed below) | 57 |
| historical | 10 |
| excluded (target inside `.agents/rules/`) | 17 |

The 57 ambiguous references point at targets that do not exist and have no unique existing counterpart. They cluster in packaging/inventory code and its tests (`domain/packaging/constants.py`, `use_cases/packaging/inventory/{lock_checks,overlay,classifier}.py`, `tests/packaging/*`, `tests/unit/test_shared_corpus_standard.py`) and read as fixture/hypothetical host-layout corpora rather than live calls. Target groups:

- `.agents/quarantine/…` — 13 refs (whole subtree absent)
- `.agents/skills/_shared/{a_law.md, stray.md}` — 10 refs (files absent; `_shared/` exists)
- `.agents/agents/…`, `.agents/archive/…`, `.agents/operad/…`, `.agents/teamwork/…`, `.agents/antibodies`, `.agents/anti_skills`, `.agents/migrations/inventory.json` — 15 refs (subtrees absent)
- `.agents/skills/{woland/scripts/run.py, governance-pfp/scripts/check_pfp.py, governance-pfp/scripts/check_symbol_game.py, large.py, review, only-in-default-host, ooutwire/, _templates/big_template.md}` — 8 refs
- `.agents/workflows/{local.md, wf_strategic_compaction.md}`, `.agents/skill_operads/operad_signature` (extensionless; the `.json` exists and resolves separately), `.agents/.../ARCHITECTURE.md`, `.agents/.codex/.claude` — 6 refs
- misc singletons — 5 refs

No repairs were made in this direction: no broken target had a unique plausible destination.

### 3b. .agents → operations (133 references)

| State | Count |
|---|---|
| resolved | 117 |
| repaired | 4 |
| ambiguous (broken, listed below) | 12 |

**Repaired** (unique basename match inside operations; commit `f94f9c705`):

| Source | Was | Now |
|---|---|---|
| `.agents/skills/_shared/constraints.md:115,127` | `omega_engine_operations/domain/module_shadow_scan.py` | `omega_engine_operations/domain/cicd/module_shadow_scan.py` |
| `.agents/skills/_shared/constraints.md:149` | `omega_engine_operations/use_cases/sync_cross_host_skills.py` | `omega_engine_operations/use_cases/packaging/sync_cross_host_skills.py` |
| `.agents/skills/auto-skill/references/historical_learnings.md:150` | `omega_engine_operations/use_cases/sync_cross_host_skills.py` | `omega_engine_operations/use_cases/packaging/sync_cross_host_skills.py` |

(The last is a living run instruction inside a learnings doc, not a pinned receipt — repaired on that basis.)
One apparent break, `.agents/…/rl_fail_closed_epistemic_oracle_verification_01.md:30` → `omega_engine_operations.use_cases.verification.stopping_point.AUDITORS`, **resolves**: `AUDITORS` is defined in `omega_engine_operations/use_cases/verification/stopping_point.py:142`.

**Ambiguous** (module/file absent from operations under any path — listed, untouched):

| Source | Missing target |
|---|---|
| `.agents/skills/auto-docs/SKILL.md:62,73,81` | `omega_engine_operations.use_cases.packaging.auto_docs_service` |
| `.agents/skills/techne-oeops-evidence-receipt-harness/SKILL.md:59` | `omega_engine_operations.use_cases.packaging.multi_host_skill_census` |
| `.agents/skills/techne-comment-slop-hunter-killer/SKILL.md:48,59,67` | `omega_engine_operations.use_cases.packaging.comment_slop_router` |
| `.agents/skills/techne-adversarial-refusal-bypass-auditor/SKILL.md:59` | `omega_engine_operations.use_cases.verification.adversarial_refusal_audit` |
| `.agents/skills/techne-unfalsifiable-gate-auditor/SKILL.md:54,55` | `omega_engine_operations/domain/product_planning/epic_criteria_audit.py` |
| `.agents/skills/auto-oe-autop/references/legacy_maintenance.md:48` | `omega_engine_operations/skill_operad/skill_compiler/knowledge_parity.py` (no `skill_operad/` tree exists in operations) |
| `.agents/skills/techne-documentation-manager/references/rule_details/docs/rl_documentation_estate_and_submodule_layout_01.md:20` | `omega_engine_operations/skill_operad/_docs/` (same absence) |

---

## 4. Operations' old `omega_engine_*` crate references (commit `f94f9c705`)

Census: 1,059 references in operations. **471 are historical** (receipts/historical-evidence JSONL, 15 files) — frozen, not rewritten. **584 rewritten** in 165 files; **4 listed** below as not rewritten.

Rewrites by crate (path + dotted forms):

| Old name | New home | Dotted | Path (bare) | Path (../-chain) |
|---|---|---|---|---|
| `omega_engine_operating_system` | `omega_engine/os` · `omega_engine.os` | 51 | 16 | 0 |
| `omega_engine_governance` | `omega_engine/moscow/govt` · `omega_engine.moscow.govt` | 19 | 106 | 1 |
| `omega_engine_woland` | `omega_engine/moscow/woland` · `omega_engine.moscow.woland` | 105 | 96 | 0 |
| `omega_engine_pfp` | `omega_engine/moscow/symbol_game` · `omega_engine.moscow.symbol_game` | 94 | 43 | 0 |
| `omega_engine_operads` | `omega_engine/moscow/operads` · `omega_engine.moscow.operads` | 0 | 53 | 0 |
| `omega_engine_cognitive_operations`, `omega_engine_eis`, `omega_engine_pciv` | moscow/cogops, moscow/eis, moscow/pciv | 0 refs found | — | — |

Dotted-form basis (verified on disk before rewriting): each target package directory carries `__init__.py`; `omega_engine/` and `omega_engine/moscow/` are namespace-package directories; the estate already uses the `omega_engine.moscow.operads` dotted form in 686 files inside `omega_engine/moscow/` and 23 files inside operations itself. No directory named `omega_engine_*` (old names) survives anywhere in the tree.

Post-rewrite verification: 261 root-relative path tokens and 260 dotted tokens resolve to existing files/packages. Non-resolving remainders are decomposition debt, not rewrite errors — the prefix is correct but the deeper path changed during decomposition (e.g. `omega_engine.moscow.symbol_game.domain.ast_cochain.*` modules now live under `domain/bounded_contexts/…`; `omega_engine/moscow/woland/infrastructure/providers/adapters/openrouter.py` was split into `openrouter_*.py`), or the token is a synthetic fixture name inside operations' own tests (e.g. `omega_engine/moscow/govt/contracts/packet.json`). Full miss list was enumerated during the run; the classes above cover all 92 path + 30 dotted misses.

**Not rewritten (4):**

| Source | Reference | Reason |
|---|---|---|
| `omega_engine_operations/documentation/oeoperations/_design_docs/README.md:25` | link target `https://github.com/dbccpage/anomalon/…/omega_engine_pfp/` | external-repo URL; link text updated, URL left |
| `omega_engine_operations/documentation/oeoperations/_design_docs/omega_engine_components.md:953–955` | `../../../../py/omega_engine_governance/contracts/{kinds,schema,sealed}.py` | `py/` segment form — broken at base (no `py/` tree), no unambiguous root; link texts updated, targets left |

---

## 5. AGENTS.md projection sync (commit `a74e9a627`)

Canonical source: `omega_engine/moscow/operads/documentation/host_instructions.md`. At base it was byte-identical (blob `e094135e`) to three projections. All four files received the **identical** update in one commit and were re-verified byte-identical afterwards:

- `omega_engine/moscow/operads/documentation/host_instructions.md` (source)
- `.agents/AGENTS.md`
- `.claude/AGENTS.md`
- `.codex/AGENTS.md`

Update contents (path references only; prose untouched): `omega_engine_operads/` → `omega_engine/moscow/operads/` (91 occurrences), `omega_engine_governance/` → `omega_engine/moscow/govt/` (8), `omega_engine_woland/` → `omega_engine/moscow/woland/` (1), `omega_engine_woland.` → `omega_engine.moscow.woland.` (1, the `credential_source.resolve_credential` dotted path — same layout verification as §4), and the line-18 crates sentence: gates' compiled Rust crates now read `src/omega_engine_v0_runtime/crates/` instead of `omega_engine/crates_rs/` (crate names unchanged). Zero old-form references remain in any of the four files.

**Divergent / absent projections — NOT overwritten:**

| File | State |
|---|---|
| `AGENTS.md` (repo root) | divergent (blob `48937300` ≠ source) — left untouched, listed here |
| `CLAUDE.md` (repo root) | divergent (blob `fb33911b` ≠ source) — left untouched, listed here |
| `GEMINI.md` | absent on base `2125cb27` |
| `.grok/AGENTS.md` | absent on base `2125cb27` |

Note: the crates sentence in §5 is written against the **exhaustion end state**. On this branch's base, `omega_contracts`, `omega_policy`, and `omega_certifiers` still live under `omega_engine/crates_rs/` (`omega_solvers` is already in the runtime tree); the sentence becomes accurate when the exhaustion PR merges — see §6, item 1.

---

## 6. Residual checklist — what must land before the estate reads green

- [x] **Exhaustion PR merges first**: PR #2033 merged (squash `3d9a42fd2`); the §5 crates sentence now describes the real tree, and this branch has merged main @ `3e09b193f` (§7).
- [ ] **This PR merges after it** (branch `arlo/oe-side-quest`, delivered by bundle; merge is Jeremy's).
- [ ] crates_rs residual after exhaustion: shared `tests` package + two shared root sources remain in `omega_engine/crates_rs/` by design (obligations item 8) — retirement decision is Jeremy's.
- [ ] Runtime execution seam: no call site yet connects the v0 runtime to the four operads crates (obligations item 1) — design decision owed, no glue invented.
- [ ] `SOURCE.json` schema split (provenance fields vs live locators) — obligations item 6.
- [ ] D-pass coverage debt in unmaterialized trees: references to `omega_engine_applications` and to old `omega_engine_*` homes in the un-swept parts of `atlas/`, `dag/`, `experiments/`, `fm/`, etc. were not touched by this run (§1 coverage note).
- [ ] `.agents` skills carry their own old-path references (e.g. `omega_engine_operads/…` script paths in skill bodies) — only the AGENTS.md projections were updated (§5); a skills-body sweep was not commissioned.
- [ ] The 57 ambiguous operations → .agents references (§3a) and 12 ambiguous .agents → operations references (§3b) need owner decisions: create the targets, retarget the references, or retire the fixtures.
- [ ] The 26 severed-by-design references (§2) stay dangling until the owning skills are updated to the built-in-code reality.
- [ ] Decomposition-depth mismatches (§4): symbol_game `bounded_contexts` restructure and woland `openrouter_*` split mean some repointed operations references name modules that moved deeper — a per-module reconciliation pass is owed.
- [ ] Inside `omega_engine/moscow/` itself, the moved trees still carry old-name self-references (e.g. 1,151 files referencing `omega_engine_woland` inside moscow) — untouched by this run, D-pass debt.
- [ ] Pre-existing breakage observed, not caused by tonight's moves and not repaired: `omega_engine_operations/tests/packaging/test_wdp_kernel_installed_boundary.py` projects a wheel from a repo-root `pyproject.toml` and `omega_engine/__init__.py`, neither of which exists on the base.
- [ ] Root `AGENTS.md` and `CLAUDE.md` divergence from the host-instructions source (§5) needs an owner ruling: re-sync, or accept them as host-specific documents.

---

## 7. Corrective pass — historical custody restoration (2027-01-01, later)

An external review of this PR returned AMBER with one P0 custody defect class: the §4 repointing pass had rewritten constants and records that are **bound to pinned historical revisions, hashes, or byte headers**. A relocation does not retroactively change historical Git objects, so a historical path paired with its historical revision/hash must keep its historical value; current-tree resolution belongs in separate, clearly named locators. Correction commit `14f4f7b5a` (on top of the original six commits, under the `2125cb27` base), followed by a clean merge of main @ `3e09b193f` (merge commit `bdd17cb53`, zero conflicts). AuthorityEffect: None. No builds or tests run.

### 7.1 Restored

| File | What was restored | Basis |
|---|---|---|
| `omega_engine_operations/use_cases/verification/woland_forward_custody.py` | `OLD_SOURCE`, `NEW_SOURCE`, `_OLD_HEADER`, `_NEW_HEADER` to the `omega_engine_woland/…` forms | Bound to `SOURCE_REVISION` `bce7bfbe…` / `SUCCESSOR_REVISION` `bd3fbdb9…` (P0) |
| `omega_engine_operations/use_cases/verification/woland_consolidation.py` | All four `destination()` return forms to `omega_engine_woland/…` | `destination()` is a "total mapping over the pinned old tree" (`BASE` `ccbe11fc…`) replayed against the pinned 20260906 consolidation manifest; the module's separate `forward_targets` mechanism remains the current-resolution path |
| `omega_engine_operations/tests/unit/test_woland_forward_custody.py` | `BEFORE` byte-header fixture to `file_location: omega_engine_woland/domain/research` | Fixture replicating the historical file's bytes; `AFTER` derives from it |
| `omega_engine_operations/use_cases/verification/system_red_team/publish.py` | `affected_source_anchors` + `owning_component` in the RT-WOLAND-001, RT-INTEGRATION-001, and source-binding findings | Recorded observations of previously run attacks/audits, with line-pinned anchors (`act_helpers.py:323; :426; :446`) and a pinned-Windows-main audit prerequisite |
| `omega_engine_operations/use_cases/verification/system_red_team/publish_contracts.py` | `affected_source_anchors` + `owning_component` in the contract-packet finding; all five python-baseline findings' anchors and one quoted `actual_behavior` | Pinned Git-object census record; baseline findings quote a specific past run ("The Python baseline reported 733 canonical files where the gate expected 728…") with line-pinned anchors |
| `src/omega_engine_v0_runtime/crates/omega_prompt_workbench/src/catalog/workbench_ops.v1.json` | All five `source` fields to `omega_engine_applications/prompt_workbench/catalog/…` | Historical attribution prose ("…, proposed 2026-11-06 from mission Part III operation N"); the `source` field is a free-text provenance string, not a resolved path. **Discrepancy recorded:** the repointed destination `apps/prompt_workbench/catalog/workbench_ops.v1.json` does not exist — no `prompt_workbench/` or `catalog/` exists under `apps/` (the moved folder is `apps/prompt_workbench_bench/`, which has no `catalog/`), and the original path did not exist at base either; it is a citation, not a locator |
| `atlas/000_SRC_CLASSIFICATION_AUDIT.json` | `external_exact_duplicates` in 8 rows to the `omega_engine_applications/…` values (whole file byte-identical to base again) | Frozen census rows binding each file to its `git_object_id`; the duplicate locations were observations at audit time. Current locations of those duplicates are the `apps/anomalon_web/…` paths per §1 |
| `omega_engine_operations/documentation/oeoperations/_design_docs/README.md` | The Symbol Game note's link texts to `omega_engine_pfp/` forms | The note's URLs are pinned to another repo's commit (`anomalon@911abc920…`), where the folder is `omega_engine_pfp/`; rewritten text contradicted its own pinned URLs. This supersedes the §4 "link text updated" disposition for this file |

### 7.2 Split — historical restored, separate current locator added

| File | Historical (restored) | Current locator (added) |
|---|---|---|
| `woland_forward_custody.py` | `OLD_SOURCE` / `NEW_SOURCE` (capsule binding only) | `CURRENT_OLD_SOURCE` / `CURRENT_NEW_SOURCE` (`omega_engine/moscow/woland/…`), used solely by `_require_current_forward_paths`. Verified on the current tree: the new-source file exists as a regular file; the old-source path is absent |
| `omega_engine_operations/tests/unit/test_born_native_migration.py` | `binding_path` = `omega_engine_governance/contracts/contracts_omega_engine_crates/omega_contracts/reviewed_source_bindings.v1.json`, used only for the `git cat-file blob a477befe…:<path>` lookup at the pinned source commit | `current_binding_path` = `omega_engine/moscow/govt/contracts/contracts_oe/omega_contracts/reviewed_source_bindings.v1.json` for the current-tree read. **Discrepancy recorded:** the mechanically repointed form (`…/contracts_omega_engine_crates/…` under moscow/govt) does not exist; the verified current file is under `contracts_oe/` (decomposition-depth debt of the §4 class). The bindings file itself was not modified by this branch |

### 7.3 Kept rewrites (judged functional / current, with reasons)

- `system_red_team/publish_contracts.py`: `_contract_packet_surface()` path classifier, `_external_woland_reference_hits()` exclusion set, the `_read_tracked_text()` reads and `source_path(s)` fields in `woland_topology_summary()`, the `tracked_canonical_woland_files` prefix count, and `_python_failure_component()` prefixes — all resolve against the **current** tree at scan time. The `woland_topology_findings()` anchors were also kept rewritten: they mirror the live topology scan's own `source_paths`, so restoring them would make the finding disagree with the evidence gathered in the same run. Recorded here as a judged ambiguity, resolved toward current-scan consistency.
- `system_red_team/publish.py`: `owner_for_case()` RT-OEWAS return value — a routing label for newly published findings, not a record.
- `omega_engine_operations/use_cases/cicd/challenge_harness_reviewed.py`: path/sha256 tuples in `REVIEWED_NONEXECUTING_CONTEXTS` kept rewritten — the binding is path↔**content** hash, and the moves were content-preserving. Re-verified in this pass: every tuple the branch rewrote still hashes to its recorded sha256 at the new path. Two tuples the branch did **not** touch are already stale at base and are left alone: `omega_engine/moscow/operads/tests/unit/test_typed_workflow_wire.py` (recorded `604ec1e6…`, actual `cd3a3674…` at base and at HEAD) and `omega_engine_epistemic_immune_system/domain/pharmacy_templates.py` (absent at base).

### 7.4 Verification of the restored custody constants (item: pinned-object check)

The two pinned revisions are **not reachable in this clone**: neither commit object is present locally, and the origin remote answers `upload-pack: not our ref` for `bce7bfbe…` (the capsule design is deliberately repository-independent — replay works from the shipped event's embedded objects). Verification was therefore performed against the shipped capsule event `omega_engine_operations/receipts/historical_evidence_20261011/omega_campaign/woland_live_residual_forward_custody_20260906.json` (untouched by this branch), whose embedded objects are the pinned revisions' own objects:

- All 19 capsule objects re-hash to their stated Git object IDs.
- Successor commit's parent is exactly `bce7bfbe…` (B.parent == A).
- `OLD_SOURCE` resolves at A to blob `612bbc74b7ca598a6cc33bda23a44f6850ef8e3a`, sha256 `33d64506cc2c60914d1d172670bc828ea88830c7a5c6952779631983509269ff` — matches the event record.
- `NEW_SOURCE` resolves at B to blob `a92245548faeb2e8ad5d3b23b75a28be79008a34`, sha256 `79e5a8376ddbc1c96012ac285c2d96f6f6d5bf63b2eb61f12a02fe5ea214d061` — matches the event record.
- Neither path exists at the other revision; modes identical (`100644`); `_OLD_HEADER` occurs exactly once in the predecessor blob; successor bytes == predecessor bytes with the single `_OLD_HEADER` → `_NEW_HEADER` swap.
- The event record itself carries the restored (original) path values — the branch's rewrite had made the verifier inconsistent with its own shipped event.

### 7.5 Same-class sweep (diff-scoped, this branch only)

Method: over `git diff 2125cb27..8fbd58218` — 650 content-changed files; 127 carry custody signals (40/64-hex constants, `SOURCE_REVISION`-style names, `sha256`, `pinned`, `file_location`, `git_blob`) in current content. Line-level triage (hex or header signal on a changed line) flagged 5 files; a hunk-context pass (hex constant sharing a hunk with a path change) flagged 2 more; the two custody-adjacent files from §7.1 were judged on their merits. Outcomes: restores/splits in §7.1–7.2; `challenge_harness_reviewed.py` verified sound (§7.3); this crosswalk itself (its only hex is the base pin it quotes) cleared; the remaining 119 signal-carrying files cleared (path-only rewrites, no hex on any changed line, no hex in any path-change hunk). Whole-diff value check: **no hex constant value was altered anywhere in the branch** — the only removed hex values are inside the intentionally deleted `.agents/patterns/` files (§2), and the only added one is this crosswalk quoting its base pin.

### 7.6 Post-merge verification (Git-object comparisons, final HEAD)

- `.agents/rules/` tree object identical at base and final HEAD: `9dbd8003d508aaa95483ed0f4e48444694ecb9de` (57 entries) — untouched, as instructed.
- Applications relocation: 1,327 files under `omega_engine_applications/` at base; the move commit `24267f8d4` carries exactly 1,327 rename lines; `apps/` at final HEAD holds 1,329 files = 1,327 moved + pre-existing `README.md` + this crosswalk; `omega_engine_applications/` is empty at final HEAD. (A cumulative multi-commit `git diff --summary` shows 1,316 rename lines — a pairing artifact for files both renamed and later edited on the branch; the tree censuses above are the authoritative counts.)
- `.agents/patterns/` and `.agents/memory/` absent at final HEAD (deletions stand; not restored by this pass).

---

*End of crosswalk. This file is a living record: update it as the residual items close.*
