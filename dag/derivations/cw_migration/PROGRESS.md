# Cognitive warfare migration progress

M01 to M15 are done (rewritten as DAG nodes). M16 is partial: Lean and Rust only, its nodes DER-10563..DER-10567 and OWE-8031 are not in the DAG yet. M16 to M35 were bulk-copied on 2026-11-17: the files are in omega_codex byte for byte (Lean ported to 4.33 and made choice-free), but they are not yet registered as DAG nodes. See the bulk move section below.

| id | theme | status |
|---|---|---|
| M01 | paper 000 relational memory and embedded limits | done |
| M02 | paper 001 contextual prediction and self-certification | done |
| M03 | paper 002 institutions that can know | done |
| M04 | paper 003 Bell extensions and research history | done |
| M05 | papers 004-008 institutional, warfare, observer, and first-contact drafts | done |
| M06 | papers 009-014 warrant, inquiry, correction, and evaluation drafts | done |
| M07 | research dossiers, curriculum, and archive indexes | done |
| M08 | atlas spine manuscript and claim ledger | done |
| M09 | code manipulation arena | done |
| M10 | perception divergence cascades | done |
| M11 | deficiency LP and bounded loss | done |
| M12 | probabilistic gluing and cycle repair | done |
| M13 | cochain and context boundaries | done |
| M14 | guarded query and latency planning | done |
| M15 | report fibers, memory, and ranking | done |
| M16 | synthetic trials and repository audit | partial; source crate copied |
| M17 | claim graph, catalogue, and axiom census | copied, not registered |
| M18 | observer editions, Bell replay, and obligation fixtures | copied, not registered |
| M19 | report memory, admission, and comparison horizons | copied, not registered |
| M20 | query and intervention planning | copied, not registered |
| M21 | deficiency and recovery certificates | copied, not registered |
| M22 | gluing, cycles, and cochain repair | copied, not registered |
| M23 | programme claim ledger and experiments | copied, not registered |
| M24 | plans, budgets, and self-step | copied, not registered |
| M25 | integer loss and rational profile defect | partly copied: Rat Lean owed at OWE-8032 |
| M26 | cycle, CHSH, click, and pairwise obstruction | partly copied: Rat Lean owed at OWE-8032 |
| M27 | cochain exactness and section gluing | partly copied: Rat Lean owed at OWE-8032 |
| M28 | report words, ranking, stopping, and latency | copied, not registered |
| M29 | institution, inquiry, and perception divergence | copied, not registered |
| M30 | observer-context replay fixtures | copied, not registered |
| M31 | institution replay fixtures | copied, not registered |
| M32 | deception-correction replay fixtures | copied, not registered |
| M33 | situated-practice replay fixtures | copied, not registered |
| M34 | finite-cover replay fixtures | copied, not registered |
| M35 | archive reading and owed-node census | copied, not registered |



## Bulk move, 2026-11-17

Source: cognitive_warfare@75e7487a. Every M16..M35 row in source_receipts.md now says where its file went.

- Lean: 23 files in lean4/CognitiveWarfare/Source/, lean_lib CognitiveWarfareSource. Ported from 4.35 to 4.33 with three name shims (if_pos, if_neg, dif_pos) and a Max instance. Classical.choice was removed from all 1,994 constants, so every axiom is propext or Quot.sound. Some theorems gained decidability hypotheses, listed in the PR. InstitutionsCore.lean is the Paper 002 Core.lean with Image as a quotient.
- Lean owed: WeightedProfileDefect, RationalChshGluing, BinaryCycleFeasibility, OneClickGluing and CochainExactness use core Rat and grind, which bring in Classical.choice. Their port to the Q rationals is owed at OWE-8032.
- Rust: the source crate is in code/cognitive_warfare (standalone, own Cargo.lock), and all 325 of its tests pass. Data paths point at dag/derivations/cw_migration/source. Four self-audit binaries of the old repository layout were not carried, and neither was tests/ranking_public_features.rs, which needs 13 MB of frozen publication evidence. Ten files use f64 (ranking, economics, canonical JSON, recorded_random). They are flagged for float review and are not solvers.
- Data: 618 fixtures, READMEs, programme docs and run records are in dag/derivations/cw_migration/source/, at their source paths without the leading dag/derivations/.
- Python: 6 files not carried. replay_observer_context.py has a Rust twin. Porting the Bell next-20 replay and the papers 009-011 replay and test is owed at OWE-8033.
