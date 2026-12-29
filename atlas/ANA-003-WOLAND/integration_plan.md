# ANA-003-WOLAND — Integration Plan: one engine home in `omega_engine/`, Rust consolidated in `src/`

**AuthorityEffect:** None.
**Status:** Plan only. Nothing in this document is executed by the pass that wrote it.
**Census pin:** live `main` `2d5ce108b2f7385cf4cb2872023e621cb5631fb9`. All counts below are from files actually read at that pin (connector census; method in `paper_foundation.md` §3).
**What this plan integrates:** OS (OEOS), Moscow, Woland, the Symbol Game, Operads, EIS, and PCIV into `omega_engine/` as the single engine home, with the Rust implementation consolidated under `src/`.

---

## 1. Reconciliation with the existing route — `omega_engine/pmo/plans/aleph_2_omega/`

This plan **builds on** the Aleph→Omega transition package (Runbook.md, 20,670 B; patches `01-engine` / `02-navigation` / `03-maps`; duplicates/source-count/path-review inventories; 50-package work register). It does not invent a parallel route. What is taken, what is superseded, and why:

**Adopted unchanged (the route):**

- The delivery decision: *start with the running v0 line; move ownership one capability at a time; a migration preserves statement, hypotheses, status, and behaviour.*
- The seven-step migration procedure — Register → Classify → Map → Move behaviour → Verify → Retire → Recover — including "retirement as its own reviewed change" and "no bulk deletion".
- The destination contract's *shape*: one authoring folder per active paper, the five-file paper set (`paper.md`, `paper_claim_ledger.md`, `paper_change_log.md`, `paper_lean_reference_map.yaml`, `paper_rust_reference_map.yaml`), claim mappings recorded as exact / conditional / limited example / counterexample / unresolved / inapplicable, resolved in both directions.
- The acceptance matrix, in particular **I05** (SymbolGame: a YAML request parses to a typed response; a missing field yields a typed failure, no fabricated result) and **I06** (Woland: a failed exercise creates a candidate correction; an independent check accepts it on a held-out case; a memorized answer fails transfer).
- The inventory discipline: duplicates by exact bytes (`duplicates.csv`, 1,361,472 B — recorded by size/SHA in this census; too large to read through the connector), consumers/imports/licenses reviewed before any retirement.

**Superseded, explicitly:**

1. **Atlas numbers.** The Runbook's destination table (ANA-050-OEOS, ANA-051-MOSCOW, ANA-052-WOLAND, ANA-053-SYMBOLGAME, ANA-054-OPERADS, ANA-055-EIS, ANA-056-PCIV, ANA-006-COGOPS) is replaced by the renumbering already executed on `main`: **ANA-001-OEOS, ANA-002-MOSCOW, ANA-003-WOLAND, ANA-004-SYMBOLGAME, ANA-005-OPERADS, ANA-006-EIS, ANA-007-PCIV**, with COGOPS material under ANA-011-COGOPS and the government folders retained under their research IDs (Runbook's own ruling). The Runbook's specific routing "ANA-998-WOLAND-RETINUE → ANA-052-WOLAND" was executed first for the foundation paper (→ ANA-003) and completed on 2026-12-28 by integrating `ANA-998-WOLAND-RETINUE` into `ANA-003-WOLAND` and deleting `ANA-998-WOLAND-RETINUE` (`MOVE_LEDGER.md` Entry 3).
2. **Forwarding imports.** Runbook step 4 permits "a forwarding import when compatibility requires it". Jeremy's standing law overrides this: **no shims** — migrations rewire importers to the canonical owner and delete the old module; a forwarding layer is never the landing state. Where a move cannot yet rewire every importer, the move does not land; the file stays held with the importer list attached.
3. **The calendar.** The Runbook's Dec 26 – Jan 1 windows have elapsed. This plan is sequenced by gates (§4), not dates; a phase starts when its gate evidence exists, not when a window opens.
4. **Scope of "engine home".** The Runbook kept Python domain adapters in `omega_engine/` and the Woland substance implicitly in the v0 line. The Part B census (§2) shows the working engine is the Python tree `omega_engine_woland/` plus eight satellite `omega_engine_*` packages and the Rust `woland` crate. The target layout (§3) follows the census, not the older assumption.

**Not re-litigated:** patches 01–03 are the Runbook's local review units; this plan neither applies nor discards them. The work register's 50 packages remain the PMO's sequencing instrument; the phases in §4 map onto them by capability, and any conflict is the register's to resolve at kickoff, per the Runbook's own ownership section.

---

## 2. Ground truth — the Woland decomposition census (Part B)

Full census at the pin; every Lean/Rust/Python file read, declarations extracted by parser regex over the actual text (counts are declaration *occurrences* unless stated).

### 2.1 The three trees

| Tree | Files | Declarations | Composition |
| --- | ---: | ---: | --- |
| `omega_engine_woland/` (Python) | 933 (932 read; 1 zip, 13,436,093 B, recorded by path/size/SHA) | 6,614 (973 classes, 5,641 functions; 6,179 unique names) | `domain/` 110, `infrastructure/` 152, `use_cases/` 91, `the_master_and_margarita/` 78, `tests/` 372, `entrypoints/` 24, `program_profiles/` 25, `experiments/` 21, `documentation/` 20, `profile/` 11, `evidence/` 7, root 6, `tools/` 6, `config/` 5, `controllers/` 3, `render/` 2 |
| `src/omega_engine/woland/` (Rust crate `woland`) | 135 (134 read; the 8,154,215 B pinned DAG JSON recorded by size/SHA) | 4,878 (2,754 fn, 623 const, 575 impl, 448 struct, 256 mod, 163 enum, 36 trait, 19 type, 4 static; 3,169 unique names) | flat module files at crate root (gates, bout, dialectic, seat_cover, mam, novella, w_run, …) + `teamwork/`, `stage/`, `research_loop/`, `providers/`, `receipts/`, `bin/`, `tests/` |
| `src/omega_engine/woland_bench/` (Rust crate) | 29 (all read) | 358 (209 fn, 48 struct, 27 const, 23 mod, 17 enum, 30 impl, 2 trait, 2 type; 291 unique names) | Omega Exam lane 1: instance/disguise/host_solve/grade/runner + `learn/` (mine, reuse, transport, warm) + 2 config JSON |

### 2.2 The canonical owners they were checked against

| Owner | Files read | Declarations |
| --- | ---: | ---: |
| `fm/lean/OmegaEngine/Moscow/` (Lean: Operads 7 files, Woland 6, Govt/PCIV README stubs) | 21 | 478 (245 theorem, 159 def, 36 inductive, 33 structure, 5 abbrev) |
| `src/omega_engine_v0/` (Rust `_v0`) | 66 of 75 listed (`.rs/.md/.toml` downloaded) | 1,288 (814 fn, 133 struct, 111 impl, 76 const, 75 enum, 67 mod, …) |
| `atlas/ANA-998-WOLAND-RETINUE/` | 6 | 9 Python functions (the W-RUN checker) + the paper/ledger claim set |

### 2.3 Crosswalk — where the declarations already live

Exact-name overlap (unique declaration names shared with an owner):

| Tree | vs Lean Moscow | vs `_v0` | vs ANA-998 | vs the other Woland trees |
| --- | ---: | ---: | ---: | ---: |
| `omega_engine_woland` (6,179 names) | 1 | 20 | 2 | 152 vs Rust `woland`; 12 vs bench |
| `src/omega_engine/woland` (3,169 names) | 5 | 85 | 2 | 152 vs Python tree; 44 vs bench |
| `src/omega_engine/woland_bench` (291 names) | 1 | 26 | 1 | 44 vs Rust `woland`; 12 vs Python tree |

Per-file classification (byte-identity computed over file bytes across all mirrored trees; name-coverage = ≥50% of a file's declaration names present in one owner, ≥2 names):

| Tree | (i) already owned | (ii) unique — needs a home in the integration | (iii) artifacts / custody |
| --- | --- | --- | --- |
| `omega_engine_woland` | **1** byte-duplicate (an empty `tests/research/__init__.py`, byte-identical to the estate's other empty files — a package marker, not substance) + **1** name-covered (`infrastructure/ion_filter/budget.py`, 2/2 names in `_v0` — weak, recorded not acted on) | 517 source files + 353 test files | 60 files (evidence/, experiments/ run outputs, JSON/data records) + the 13.4 MB KCSA evidence zip |
| `src/omega_engine/woland` | **0** | 130 source files + 1 test file (`tests/w_run_closure.rs`) | 3 files (`receipts/w-run-closure.json`, `pinned_derivation_dag_17dab78b.json`, `providers/provider_output_schema_cases.json`) |
| `src/omega_engine/woland_bench` | **0** | 27 source files | 2 config JSON (`config/admission_rule_a.json`, `config/phase1_spec.json` — bench *inputs*, retained with the crate) |

**The finding the integration must respect:** at declaration level, the three Woland trees are **not duplicates of the canonical owners**. The Lean Moscow/Woland owner holds a 478-declaration kernel and the W-RUN record; `_v0` holds the RN-011…022 finite evidence; the trees hold the engine. Any "consolidation" that deletes from the trees on responsibility-level resemblance would repeat the `woland_swarm_operad.rs` error (ANA-005: determination-level ownership, components expressly NOT INTEGRATED in the claimed owner). Integration here means **moving homes and wiring**, with deletion only after a port is proven — per file, per declaration.

### 2.4 Laws checked during the census

- **One engine, purposeful seats.** The Retinue configuration (`the_master_and_margarita/wolands_retinue.yaml`, v0.7.0) states the forge law directly: Hella receives every prompt first and runs Prompt Geometry; Begemot constructs exactly three candidates; Koroviev opposes in detail; Woland adjudicates routing to the Master/review; antibodies/operads are mined from the conversation, candidate-only, never self-promoting; `narrative.md`/`Novella.md` render from the custody-bound conversation, never invented after the fact. 26 per-seat character sheets exist. **Flag (source's own wording, not normalized):** `omega_engine_woland/__init__.py` calls the package a "7-Act **Swarm** Engine" — the plan records the tension with the one-engine law; renaming is Jeremy's call, not a migration side-effect.
- **Councils.** Zero occurrences of `promaster`, `first-master`, or `second-master` (in any hyphen/underscore form) in the three trees, the Lean owner, or `_v0`. `Procurator` is used correctly (Thanatos Procurator mapping; Pilate as Fifth Procurator of Judea). No naming-law violation to repair in these trees.
- **Authority.** `AuthorityEffect: None` (or `::None`) in 600+ files across the trees; the two apparent exceptions read "Strictly 'None'". No file grants authority. The Rust crate states it plainly: "not a version after v013… does not open a socket, call a model, or move an archive path."
- **Licences.** The `woland` and `woland_bench` crates take `license.workspace = true` — they inherit the `src/omega_engine` workspace licence; no licence text is carried inside the three trees themselves, and **no PolyForm-Noncommercial text or identifier was found in them**. The PolyForm-licensed Moscow operads crate (`code/rust/omega_engine/moscow/operads`, ANA-005 pass) is a different tree; nothing in this plan moves code between it and the Woland trees, so no licence mixing arises in the planned moves. Any future move that would carry operads code into the `woland` crate must re-run this check first (gate G5, §4).

### 2.5 Deletion candidates (report only — nothing deleted by this pass)

Substantive source deletions justified by proven coverage: **zero**. The one byte-duplicate is an empty package marker; deleting it is pointless and is **not** recommended. Custody transfers (moves to evidence custody, *not* deletions) for a later gated pass: 66 files — the 60 artifact files + KCSA zip in `omega_engine_woland/`, the 3 receipt/data files in `src/omega_engine/woland/`, and — only if the bench is ever retired, which this plan does not propose — its 2 config inputs. Every other file in the three trees is either unique source or its tests.

---

## 3. Target layout — when the integration is done

**Papers (atlas).** One authoring folder per program, five-file contract, at the renumbered homes: ANA-001-OEOS, ANA-002-MOSCOW, **ANA-003-WOLAND** (this folder; holds the W-RUN / Retinue & RN-011..022 paper integrated from `ANA-998-WOLAND-RETINUE`, with `paper_foundation.md` as the interim engine-wide status source until the full census-based chapter is added), ANA-004-SYMBOLGAME, ANA-005-OPERADS, ANA-006-EIS, ANA-007-PCIV, ANA-011-COGOPS. (`ANA-998-WOLAND-RETINUE` was integrated here and deleted on 2026-12-28.)

**Engine home — `omega_engine/`.** The single Python/product home, extending what is already there (`alephir/`, `os/`, `pmo/`):

| Target | Source today | Notes |
| --- | --- | --- |
| `omega_engine/woland/` | `omega_engine_woland/` (933 files) | The Python engine whole: domain, infrastructure, use_cases, entrypoints, the_master_and_margarita, tests. Package renamed on the move; importers rewired in the same change (no shim package left behind). |
| `omega_engine/eis/` | `omega_engine_eis/` | OEEIS, "the one owner of the package's immune logic" (its own docstring). |
| `omega_engine/pciv/` | `omega_engine_pciv/` | Prompt Civilization package. |
| `omega_engine/pfp/` | `omega_engine_pfp/` | PFP + Symbol Game bounded context; provenance (`SOURCE.json`, public PFP repo) travels with it. |
| `omega_engine/operads/` | `omega_engine_operads/` | OEOP Python package — **the same tree as ANA-005's "Tree 1"** (4,066 files), held in full by that pass: 177 external Python importers, no rewire target. Its move is gated on solving that importer problem (Phase 3 note). Distinct from the Lean operads owner and from ANA-005's Rust crate — three homes, three kinds (paper / Lean kernel / Python capability layer), named as such in ANA-005's paper. |
| `omega_engine/cogops/` | `omega_engine_cognitive_operations/` | COGOPS bounded context. |
| `omega_engine/operations/` | `omega_engine_operations/` | Verification/self-audit tooling (oeops). |
| `omega_engine/government/` | `omega_engine_government/` | OEGOV document corpus. **Remains unhooked**: instruments, not powers. |
| `omega_engine/applications/` | `omega_engine_applications/` | WDP product frames / abstention-governor consumer. |
| `omega_engine/moscow/` | already present (scaffolding) | Stays the *contract* subtree (its symbol_game/woland/operads folders are 0-byte READMEs today); it is not a second code home. The plan deletes nothing there; ANA-002's paper states what the subtree is for, or the subtree is retired in its own gated pass. |
| `omega_engine/os/` | already present | OEOS: event chain + OS contracts. |
| `omega_engine/alephir/` | already present | AlephIR Python orchestration (unchanged by this plan). |

**Rust — `src/`.** `src/omega_engine/woland/` is already the canonical Rust Woland home (single crate, workspace licence, sibling dependencies on `type`, `wdp`, `symbol_game_runtime`, `epistemic_immune_system`, `operads` — the integration wiring already exists in its manifest). `src/omega_engine/woland_bench/` stays a separate bench crate (measurement instrument, not engine). `src/omega_engine_v0/` + `src/omega_engine_v0_runtime/` stay as the v0 evidence line per the Runbook's delivery decision, until a capability-by-capability port into `src/omega_engine/` is proven — not bulk-moved. `src/aleph`, `src/alephir`, `src/math` (and the `code/rust/math` recomposition already in flight elsewhere) are outside this plan's moves.

**Lean — `fm/lean/OmegaEngine/`.** Unchanged as canonical owner: `Moscow/Operads`, `Moscow/Woland` (RetinueRun + the four kernels), `OS/`. The ANA-005 staged Lean modules (PlanarGraftSystem, SymmetricOperadSpec, Crosswalk, AxiomAudit) integrate into the repo's own `fm/lean` lakefile in their own phase (they were verified in a scratch build only — foundation paper §2.6).

---

## 4. Sequence — phases and gates

Every phase follows the Runbook procedure (Register → Classify → Map → Move → Verify → Retire → Recover). A phase's *Retire* step is always a separate reviewed change. Common gates, referenced below:

- **G1 Coverage:** declaration-level crosswalk for the moving tree against its target owner, reproduced from the files (the §2 method), showing every declaration either byte-identical, diff-verified absorbed, or carried as new content in the target — none unaccounted.
- **G2 Importers:** repo-wide importer census (Python import graph / Cargo path-deps / Lean imports / CI and workflow references) with every importer rewired in the same change. Zero unexplained consumers before Retire.
- **G3 Replay:** the tree's own tests run at the target location with the same results as at the source location (Python: the tree's test suite; Rust: `cargo test` for the crate; Lean: pinned-toolchain build + axiom audit where the owner has one).
- **G4 Custody:** receipts, run records, evidence zips, and pinned data files are inventoried before the move and land in evidence custody — never deleted as "duplicates", never silently dropped for failing to download/read.
- **G5 Licences & naming:** licence check (no PolyForm↔permissive mixing) and naming-law check (council titles; seat names; no master/promaster variants introduced) re-run on the moved tree.

| Phase | Move | Gates | Lands after |
| --- | --- | --- | --- |
| **0. Papers first** | This package: foundation paper + this plan + MOVE_LEDGER into ANA-003; `ANA-998-WOLAND-RETINUE` integrated into ANA-003 (2026-12-28); broader ANA-003 engine chapter written from the §2 census. | Census in this plan; paper review. | — (completed for foundation + ANA-998) |
| **1. Rust consolidation (no move needed)** | Verify `src/omega_engine/woland` builds in-workspace at the pin; register `woland_bench` as the standing transfer instrument (I06); record both crates' receipts. The Rust integration is *verification*, not migration — the crate is already home. | G3 (cargo), G5. | Phase 0 |
| **2. EIS** | `omega_engine_eis/` → `omega_engine/eis/`; ANA-006 paper completed from the package (pharmacy/admission discipline as its claim set). Smallest satellite, single stated owner — the pilot move. | G1–G5. | Phase 1 |
| **3. PCIV, Operads (Python), Operations** | `omega_engine_pciv/` → `omega_engine/pciv/`; `omega_engine_operations/` → `omega_engine/operations/`; `omega_engine_operads/` → `omega_engine/operads/` **only when its ANA-005 hold clears** (177 external importers rewired or the tree's Python consumers retired first — until then this row is blocked, not scheduled). One package per PR. | G1–G5 each. | Phase 2 (pattern proven) |
| **4. PFP / Symbol Game** | `omega_engine_pfp/` → `omega_engine/pfp/`; ANA-004's paper gains the full-discipline description (foundation §2.4) and its ledger stops being a stub — claims mapped to `symbol_game_runtime` (Rust), the PFP package, and the ANA-004 Lean tree in both directions (Runbook destination contract). Acceptance I05 demonstrated on the moved tree. | G1–G5 + I05. | Phase 3 |
| **5. COGOPS + Government + Applications** | `omega_engine_cognitive_operations/` → `omega_engine/cogops/`; `omega_engine_government/` → `omega_engine/government/` (documents only; still unhooked); `omega_engine_applications/` → `omega_engine/applications/`. | G1–G5 each. | Phase 3 |
| **6. The Woland Python tree** | `omega_engine_woland/` → `omega_engine/woland/`. The largest move (933 files, 372 of them tests): package rename + full importer rewire in one change; Retinue registries and narrative custody move byte-identically (G4 applies to `the_master_and_margarita/` as configuration *and* record); W-RUN Python checker references (ANA-998) updated by rewire, not by a forwarding package. Acceptance I06 demonstrated via the bench crate on the moved tree. | G1–G5 + I06. | Phases 2–5 (every satellite already home, so the tree's imports point at final locations) |
| **7. Lean integration** | ANA-005's staged Lean modules into the `fm/lean` lakefile build (repo's own build, not scratch); axiom audit re-run; foundation paper §2.6 fence lifted only on that evidence. | G3 (Lean), G5. | Phase 0; independent of 2–6 |
| **8. `code/` disposition** | Census-first (this plan does **not** presume): `code/rust` and `code/python` get the §2 treatment (declaration crosswalk vs `src/` owners) before any disposition is proposed. The ANA-054 precedent (11 proven deletions, 194 held) is the expected shape. | G1, G2, G4 before any proposal. | Any time after Phase 1; blocks nothing |

**What lands first, concretely:** PRs already open from tonight's passes (ANA-005 package #1767, its deletions #1771, this package) merge in Jeremy's order; Phase 1 is verification-only and can run immediately; the first *move* is EIS (Phase 2), chosen because its package states its own ownership and is the smallest complete satellite.

---

## 5. Explicit non-goals

- **No new architecture.** No new engine, IR, seat, council, gate type, or abstraction is invented by this plan. Every target in §3 is an existing tree or an existing empty folder.
- **No persona invention.** The 26 seats move as configured; model assignments in `wolands_retinue.yaml` are configuration that travels, not behaviour this plan verifies or changes.
- **No authority change.** Everything integrated keeps `AuthorityEffect: None`; government material stays unhooked documents; live mode stays unauthorized (ANA-998's fence stands until its own evidence changes it).
- **No bulk deletion, no shims, no forwarding packages.** Retirements are separate reviewed changes after G1+G2, per file, with abort-if-differ SHAs — the #1756/#1771 pattern, not ledger-and-hope.
- **No claim promotion.** Moving a tree does not change any claim's evidence class. The foundation paper's residuals (transfer undemonstrated end-to-end; no corpus run; premise discovery open) are untouched by every phase here.
- **Out of scope:** the `fm/lean/Math` Mathlib tree, the Aleph numbered development, AlephIR Stage C, ANA-057 normal forms, the two byte-identical `AGENTS.md` homes (`.agents/` vs `.codex/` — recorded in the survey as a duplicate-owner fact; resolving it is a governance decision for Jeremy, not a migration step), and the root web surface (`middleware.js`, `vercel.json`).

---

## 6. Risks the census makes visible

1. **Importer gravity.** ANA-005's Tree 1 *is* `omega_engine_operads/` — held in full by 177 external Python importers with no rewire target. Its Phase 3 row is blocked on that fact, and Phase 6 must expect the same shape in `omega_engine_woland/` and budget the rewire accordingly; G2 is the phase, not a check at its end.
2. **Name collisions.** `omega_engine_operads` (Python package) vs `omega_engine/moscow/operads` (scaffolding) vs the Lean `Moscow/Operads` (kernel) vs ANA-005's staged Rust crate: four things, three names. §3's table names each once; every phase's Register step re-pins full paths, never bare names.
3. **Test mass.** 372 of the Python tree's 933 files are tests, and the satellite packages are fixture-first (fixtures frozen before native ports). A move that breaks fixture paths breaks the evidence chain, not just the build — G3 replay is therefore per-phase, not sampled.
4. **The 8.15 MB pinned DAG JSON and the 13.4 MB KCSA zip** cannot be read through the connector. Their moves are byte-level (hash before, hash after) under G4, or they do not move.
