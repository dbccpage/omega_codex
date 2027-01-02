# ANA-054-OPERADS — Paper Change Log

**AuthorityEffect:** None.

## v0.1.0 — initial population (base `9b3d51bf65e3898bcbc21edf6162d2fdccd7a4d6`)

- Populated the four scaffold files (`README.md`, `paper.md`, `paper_claim_ledger.md`, `paper_change_log.md`), all 0 bytes at pin and live main before this version (owners census §3.1).
- `paper.md`: definition landscape with the four conflicting "operad" conventions presented and fenced (Moscow Lean planar coloured kernel; govt symmetric contract definition, ShapeOnly; Tree 1 Python coloured multicategory per its own OWNERSHIP.md admission; Rust owners with canon undecided); §3 ruling that the foundational layer follows the Moscow kernel; operator ≠ operad firewall adopted from the government contracts; per-source sections for the five decomposition sources (Lean kernel, Tree 1, Trees 2–3, `code/rust/omega_engine`) and the three review-only trees (Tree 4, Trees 5–6, Tree 7); licensing fence (PolyForm-Noncommercial-1.0.0) for Rust reuse.
- `paper_claim_ledger.md`: 36 claims, `ANA054-C01`…`ANA054-C36`, each with evidence class (kernel-checked Lean / Rust test / finite check / prose-only / supplied) and a does-not-establish line; Trees 2–3 content claims recorded as NOT ESTABLISHED (`ANA054-C25`); obligations register carries owners-census Gaps 1–9, 11, 12 and govt obligations CON-L0…L3, GEN-L0…L5, META-L0…L13, none discharged.
- Added `CROSSWALK.md` with per-file appendices (`crosswalk_appendix_tree1.md`, 4,066 files; `crosswalk_appendix_trees23_code.md`, 205 files): every source file dispositioned absorbed / already-owned / cited-in-paper-only / held.
- Added `DELETION_LEDGER.md`: **0 deletion entries** — the coverage gate is met by no file in Trees 1–3 or `code/rust/omega_engine/` in this pass; held sections H1–H4 with reasons and counts (4,271 files held); custody scan for credit/attribution/license files recorded (none found in scope).
- PENDING at this version: D1 Rust crosswalk and D2 Lean crosswalk not received; all dependent sections marked PENDING and no staged code coverage claimed. A later version should land those crosswalks, revisit Trees 2–3 after a content census, and record the Rust canonical-owner ruling (owners Gap 8) when Jeremy makes it.

## v0.1.1 — `code/rust/omega_engine` integration into `code/` (2026-12-28)

- Integrated the remaining 5 files from `code/rust/omega_engine/moscow/operads/` (`src/lib.rs`, `src/parity.rs`, `src/woland_swarm_operad.rs`, `tests/parity_vectors.rs`, `tests/woland_swarm_operad.rs`) into `atlas/ANA-005-OPERADS/code/` with `code/Cargo.toml` (`omega_moscow_operads`, `PolyForm-Noncommercial-1.0.0`), re-exporting `subcolours` from `atlas/ANA-005-OPERADS/rust/` (`ana054_operads`).
- Updated `CROSSWALK.md`, `crosswalk_appendix_trees23_code.md`, `DELETION_LEDGER.md`, and `README.md`, and deleted `code/rust/omega_engine/`.

## v0.2.0 — foundational reconciliation, Lean formalization, and V0 correspondence

- Reconciled `Skill`, `Rule`, `Pattern`, `Anti-Skill`, `Anti-Rule`, `Anti-Pattern`, `Antibody`, and `Operad` under three positive mathematical roles (`Transformation`, `Constraint`, `Recognition`) plus a witnessed-failure / EIS calculus (`paper.md` §§1–12).
- Resolved `Anti-Rule` explicitly: no eighth irreducible primitive is required (`rule_violation_vs_refutation_distinct`, separating `RuleViolation` and `ClaimRefutation` while routing prohibitions and defeaters into `ScopedRule`).
- Added `atlas/ANA-005-OPERADS/lean/Foundations.lean`, wired `Ana054Operads` in `fm/lean/lakefile.toml`, updated `AxiomAudit.lean` (`24` new `#print axioms` checks, all `⊆ {propext, Quot.sound}`), and verified with `lake build Ana054Operads` (14 jobs, exit 0, zero `sorry`).
- Audited all 9 pinned source trees (`A`–`I`) against `origin/main` (`254c11bdd0`), closing the prior Tree 2–3 retrieval gap (`pfp_operads`, `omega_operad_canon`) and populating `paper_lean_reference_map.yaml`, `paper_rust_reference_map.yaml`, and `paper_claim_ledger.md` (`ANA005-C37`…`ANA005-C49`, preserving `ANA054-C01`…`ANA054-C36`).
- Added the 10 real-artifact acceptance examples and the Rust/Python V0 implementation correspondence table with prioritized backlog (`paper.md` §§10–12).
