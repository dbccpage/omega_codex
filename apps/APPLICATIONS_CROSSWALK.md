# Applications Crosswalk — Side Quest Sprints

AuthorityEffect: None
Date: 2027-01-01 (America/New_York)
Branch: `arlo/oe-side-quest`
Base pin: `2125cb2783e562b991592b7f721e6e21c87db5fc` (main, "DAG Sprint 3: Plan v3 — projection (#2028)")
Merge order: this PR merges **after** the crates_rs exhaustion PR (`arlo/oe-crates-rs-exhaust` @ `d47707aec`).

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

- [ ] **Exhaustion PR merges first**: Jeremy re-runs the bundle push for `arlo/oe-crates-rs-exhaust` @ `d47707aec` (the first push did not land; the branch is not on the remote), Arlo opens the PR, Jeremy merges. Until then: the §5 crates sentence is ahead of the tree, and `omega_types` still sits in crates_rs on main.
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

*End of crosswalk. This file is a living record: update it as the residual items close.*
