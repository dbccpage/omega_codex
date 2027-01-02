# ANA-054-OPERADS — Crosswalk

**AuthorityEffect:** None.
**Base:** `9b3d51bf65e3898bcbc21edf6162d2fdccd7a4d6`.
**Dispositions:** `absorbed-into` (staged path) / `already-owned-by` (named owner + evidence) / `cited-in-paper-only` / `held` (reason). Nothing is silently unused: every file of every source tree appears here at group level and, for the deletion-scoped trees, at per-file level in the appendices.
**PENDING inputs:** D1 Rust crosswalk (`census/d1_rust_crosswalk.md`) and D2 Lean crosswalk (`census/d2_lean_crosswalk.md`) were not received at finalization. Sections depending on them are marked PENDING; no staged code path is asserted for them.

---

## 1. Tree 1 — `omega_engine_operads/` (4,066 files, 30,984,413 B)

Per-file list (path / bytes / full blob SHA at base / disposition): `crosswalk_appendix_tree1.md`.
Group counts below are from `git ls-tree -r -l` at base (they reconcile to 4,066; the census §2 subtree table differs by one file in the small root-level groups — ls-tree at base governs).

| Group | Files | Bytes | Disposition |
| --- | ---: | ---: | --- |
| `receipts/` | 1,576 | 21,075,220 | **held** — run history (verdict JSONs, stdout/stderr logs, `.snapshot` source copies, predecessor-tree copies); not mathematics; not covered by absorption (DELETION_LEDGER §H1) |
| `skills/` | 627 | 2,826,406 | cited-in-paper-only (paper §6.4, group level); **held** — content estate, not absorbed |
| `domain/` | 473 | 750,587 | cited-in-paper-only (paper §§2.3, 6; `domain/operad/law_audit.py` cited by name, ANA054-C19); **held** — Python declarations have no staged declaration-level owner |
| `skill_operad/` | 286 | 1,523,909 | cited-in-paper-only (paper §§2.3, 6.2–6.3; OWNERSHIP.md admission and `skill_operad/json/` registry data cited); **held** — same reason |
| `tests/` | 211 | 1,389,045 | **held** — test definitions for a tree that does not stand alone (imports outside the tree, census F1); never executed in census; no staged owner |
| `patterns/` | 210 | 350,476 | cited-in-paper-only (paper §6.4, group level); **held** — content estate |
| `infrastructure/` | 209 | 843,693 | **held** — no coverage; includes the legacy models file that is one leg of the three-way colour synchronisation obligation (census §3.1) |
| `application/` | 165 | 459,825 | **held** — no coverage; operad services/ports and the DDC meta-operad engine are cited at group level in paper §3.4 of the census, not absorbed |
| `contracts/` | 66 | 138,223 | **held** — no coverage |
| `catalog/` | 60 | 120,458 | cited-in-paper-only (group level); **held** |
| `rules/` | 47 | 52,572 | cited-in-paper-only (group level; claim-hygiene rules quoted in paper §6.2 substance); **held** |
| `documentation/` | 25 | 1,104,188 | cited-in-paper-only (group level); **held** |
| `frontend/` | 25 | 71,709 | **held** — no coverage |
| `controllers/` | 17 | 30,287 | **held** — no coverage |
| `registry/` | 17 | 55,445 | **held** — provider-template data, no coverage |
| `structurebench/` | 14 | 57,589 | **held** — benchmark/evaluator code, no coverage |
| `hooks/` | 13 | 54,643 | **held** — no coverage |
| `workflows/` | 11 | 23,689 | cited-in-paper-only (group level); **held** |
| `data/` | 4 | 2,654 | **held** — no coverage |
| `migration/` | 4 | 34,201 | **held** — no coverage |
| `manifests/` | 3 | 3,015 | **held** — no coverage |
| `governance/` | 1 | 2,594 | **held** — no coverage |
| root (`__init__.py`, `ffi.py`) | 2 | 13,985 | cited-in-paper-only (`ffi.py`'s Rust-host action vocabulary, paper §2.3/census §3.4); **held** — the FFI seam's target packages are outside the tree |
| **Total** | **4,066** | **30,984,413** | 0 absorbed, 0 already-owned, 4,066 held (of which the groups marked cited-in-paper-only are also cited; citation is not coverage) |

Root files named in census §9 as content-unfetched (5 files: two `patterns/helpful/…` files, three `skills/…` files) carry census status "inventoried, not content-summarised"; their dispositions above are group dispositions and assert nothing about their contents.

## 2. Tree 2 — `src/omega_engine/operad_canon/` (23 files, 511,698 B)

Per-file list: `crosswalk_appendix_trees23_code.md`. Full inventory (path/bytes/blob SHA) is in census tree2_3, Tree 2 table; identical at pin and base.

| Group | Files | Disposition |
| --- | ---: | --- |
| Core-named modules (`canon.rs`, `compose.rs`, `graph.rs`, `planar.rs`, `subcolour.rs`, `types.rs`, `operad_canon.rs`, `operads_lib.rs`, `lib.rs`) | 9 | **held** — content NOT ESTABLISHED (census tree2_3); three competing roots among them; no declaration-level coverage. D1 may supersede — PENDING |
| `mergedrust.rs` (240,881 B) | 1 | **held** — content NOT ESTABLISHED; declaration-level duplication vs split modules NOT ESTABLISHED |
| Runtime/inventory (`operad_runtime.rs`, `op_inventory.rs`, `operad_canon.json`) | 3 | **held** — content NOT ESTABLISHED |
| Application penumbra (`estate.rs`, `immune_guards.rs`, `immune_ports.rs`, `policy.rs`, `render.rs`, `skill_garden.rs`, `skill_listing.rs`, `wire_reader.rs`, `workflow.rs`, `workflow_quotient.rs`) | 10 | **held** — content NOT ESTABLISHED; filenames indicate non-operad application material |

## 3. Tree 3 — `src/omega_engine/pfp_operads/` (175 files, 3,864,754 B)

Per-file list: `crosswalk_appendix_trees23_code.md`. Group counts from census tree2_3, Tree 3.

| Group | Files | Disposition |
| --- | ---: | --- |
| `mergedrust.rs` (1,917,294 B) | 1 | **held** — content NOT ESTABLISHED |
| `wf06…wf51` workflow-numbered files (incl. `_1` variants) | 81 | **held** — content NOT ESTABLISHED |
| Other `_1`/`_2` divergent duplicates (non-`wf`) | (included across groups; 74 suffixed files total in tree) | **held** — content NOT ESTABLISHED; no authority marker between variants |
| Named-topic `.rs` (incl. `pfp_operad.rs`, `perm.rs`, `monic.rs`, `cochain.rs`, `labelled.rs`) | ~93 (census grouping; overlaps the rows above as counted there) | **held** — content NOT ESTABLISHED |
| JSON/JSONL run artifacts (`answer.json`, `judge.json`, `run.json`, `witness.json`, `ledger_after_first_run.jsonl`, …) | 19 | **held** — run history in a source tree; additionally not covered by absorption (DELETION_LEDGER §H2) |
| `README_1.md` (20,252 B; no `README.md` exists) | 1 | **held** — content NOT ESTABLISHED (prose unread) |

Group rows follow the census's own grouping, whose categories overlap (a `wf` file can also be a `_1` file); the per-file appendix is the authoritative enumeration (175 files).

## 4. Tree 4 — `src/math/operad_theory/` (standalone crate; SURVIVES)

| Group | Disposition |
|---|---|
| Top level: `Cargo.toml` (`8be7fab5…`), `lib.rs` (`9d79bf4b…`), `python.rs` (`556ef8fd…`) and 7 subtrees (`applications`, `catalog`, `deformation`, `foundation`, `geometric`, `kernel`, `realization`; tree SHAs in census tree4 §2) | **already-owned-by** the crate itself — it is the estate's general operad-theory owner and **survives untouched**; not a decomposition source, not in deletion scope. Interior content NOT ESTABLISHED (census partial, 429); pin↔main divergence none, proven by tree SHAs |

## 5. Tree 5 — `omega_engine_government/contracts/contracts_oe/operators/` (11 YAML files, 49,076 B)

Review-only; outside deletion scope. All 11: **cited-in-paper-only** (paper §§2.5, 9.1).

| File | Cited for |
| --- | --- |
| `generator.yaml` | `OP-GENERATOR-NO-OPERAD-CLAIM`; `composition_and_operad_firewall`; GEN-L0…L5 (all "needed") |
| `meta.yaml` | `composition_firewall`; META-L0…L13 (all "needed"), incl. META-L5 |
| `constructor.yaml` | CON-L0…L3 (all "needed"); "not Operators in the strict admitted-input sense" naming note |
| `decoder.yaml`, `encoder.yaml`, `lambda.yaml`, `reducer.yaml`, `transform.yaml` | OS operator subclasses; OP-L2 Phi law, OP-L7 single-step; doctrine-string provenance |
| `projector.contract.yaml`, `retractor.contract.yaml` | thin/near-stub operator contracts; PROJ-L1/L2, RET-L1 |
| `meta_judgment.contract.yaml` | governance schema family; `operator_classes` governance-field warning; producer ≠ judge ≠ executor |

## 6. Tree 6 — `omega_engine_government/contracts/contracts_oe/mathematics/operad_theory/` (1 file, 2,867 B)

| File | Disposition |
|---|---|
| `operad.contract.yaml` | **cited-in-paper-only** — the reference symmetric definition and scope fence (paper §2.2); review-only, outside deletion scope |

## 7. Tree 7 — `omega_engine_government/_law/40_packets/` (578 files, 1,346,154 B)

Review-only; outside deletion scope. Full per-file census (path/size/blob/role/coverage) is census tree7's own table; dispositions here are by family.

| Family | Files | Disposition |
| --- | ---: | --- |
| `omega_operads_*` contract pairs (planar, operad_runtime, estate, graph, lib, workflow, policy, immune_guards, immune_ports, skill_garden) | 20 | **cited-in-paper-only** — existing `omega_operads` Rust crate's contracts; substitution delegated to that owner (paper §§3, 9.2). **already-owned-by** crate `omega_operads` in substance: ANA-054 builds nothing here |
| Operad/composition-matched packets (`omega_types_operad`, `omega_types_monoidal_types`, `omega_types_category{,_base,_errors}`, `omega_types_coherence_*`, `omega_types_morphism_id`, `omega_types_operator_signature`, `omega_types_mcts_scheduler`) | 22 (census selection §2) | **cited-in-paper-only**; `omega_types::operad` recorded as a second, unreconciled owner (ANA054-C33) |
| Symbol Game composition packets (`simplicial_composition_record`, `simplicial_boundary_report`, `skill_operand`) | 6 (3 pairs) | **cited-in-paper-only** — ∂² = 0 packet pair (ANA054-C32, supplied) and operand colour-gate |
| Authority packets (`omega_types_authority*`, `presentation_authority`, `py_carrier_authority`, …) | 12 (census selection §3) | **cited-in-paper-only** — AuthorityEffect None discipline and `compose_sequential` routing (paper §3) |
| Folder DDA contract pair (`contracts_dda_packets_v1_0_0`) | 2 | **cited-in-paper-only** — four-axis separation |
| All remaining packets | 516 | **cited-in-paper-only at family level / not individually cited** — skimmed-not-read in census (roles from `title:` fields only); no ANA-054 claim rests on any of them; nothing absorbed, nothing deleted |

## 8. `code/rust/omega_engine/` (7 files at base) — absorbed and deleted (2026-12-28)

Per-file list: `crosswalk_appendix_trees23_code.md`.

| Group | Files | Disposition |
| --- | ---: | --- |
| `moscow/operads/Cargo.toml`, `src/subcolours.rs` | 2 | **absorbed-into** `rust/` (`ana054_operads`); deleted in PR #1771 (`DELETION_EXECUTION.md`) |
| `moscow/operads/src/lib.rs`, `src/parity.rs`, `src/woland_swarm_operad.rs`, `tests/parity_vectors.rs`, `tests/woland_swarm_operad.rs` | 5 | **absorbed-into** `code/` (`omega_moscow_operads` crate, re-exporting `ana054_operads::subcolours`); `code/rust/omega_engine/` deleted (2026-12-28) |

## 9. Lean kernel — D2 PENDING

| Group | Disposition |
|---|---|
| `fm/lean/OmegaEngine/Moscow/Operads/` (6 modules + barrel, 332 col-0 decls) | **already-owned-by** the Moscow Operads Lean owner — it is ANA-005's foundational layer (`paper.md` §5 ruling) and is **not moved**. The staged package layer (`Crosswalk.lean`, `PlanarGraftSystem.lean`, `SymmetricOperadSpec.lean`, `Foundations.lean`, `AxiomAudit.lean`) is wired in `fm/lean/lakefile.toml` (`Ana054Operads`) and verified via `lake build Ana054Operads` (14 jobs, exit 0) |

## 9a. v0.2.0 Local Verification Updates (`origin/main` = `bb57ce990d`)

- **Historical Pins A–I Verified:** `git diff <pin>..origin/main` confirms zero byte divergence on `omega_engine_eis/antiskills`, `omega_engine_operads/{rules,skill_operad}`, `omega_engine/moscow/operads{,/anti_pattern_hunter}`, `src/omega_engine_v0_runtime/crates/{omega_operad_theory,omega_operad_canon}`, and `omega_engine/crates_rs/pfp_operads`; `omega_engine_operads/skills/` changed only in 4 `skills/woland/` files (PR #2010).
- **Rust Owners Inspected Directly (superseding Tree 2–3 HTTP-429 note):** `pfp_operads` (`laws.rs`, `ledger.rs`, `repair.rs`, `families/immune_port.rs`), `omega_operad_canon`, `omega_operad_theory`, `omega_epistemic_immune_system` (`anti_skill.rs`, `danger_gate.rs`, `admission.rs`, `activation.rs`), `omega_operads`, and `omega_symbol_game_runtime/src/operad.rs` are audited at declaration level in `paper.md` §11 and `paper_rust_reference_map.yaml`. No files are deleted in this consolidation.

## 10. Summary counts

| Tree | Files | Absorbed | Already-owned | Cited-only | Held | Deleted-ledgered |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 `omega_engine_operads/` | 4,066 | 0 | 0 | (groups, §1) | 4,066 | 0 |
| 2 `operad_canon/` | 23 | 0 | 0 | 0 | 23 | 0 |
| 3 `pfp_operads/` | 175 | 0 | 0 | 0 | 175 | 0 |
| 4 `operad_theory/` | ≥3 + 7 subtrees (total NOT ESTABLISHED) | — | all (survives) | — | 0 | 0 (out of scope) |
| 5 `operators/` | 11 | 0 | 0 | 11 | 0 | 0 (out of scope) |
| 6 `operad_theory/` (govt) | 1 | 0 | 0 | 1 | 0 | 0 (out of scope) |
| 7 `_law/40_packets/` | 578 | 0 | 20 (in substance) | 578 | 0 | 0 (out of scope) |
| `code/rust/omega_engine/` | 7 | 7 (2 in `rust/`, 5 in `code/`) | 0 | 0 | 0 | 7 (deleted after absorption) |
