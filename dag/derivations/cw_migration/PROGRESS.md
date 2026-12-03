# Cognitive warfare migration progress

M01 to M15 are done (rewritten as DAG nodes). M16 to M35 were bulk-copied on 2026-11-17: the files are in omega_codex byte for byte (Lean ported to 4.33 and made choice-free). They are registered as DER-10563 through DER-10602 and OWE-8031 through OWE-8034; see der_10568_bulk_registration.md. Milestones with no Lean receipt and no admitted Rust check are owed nodes. See the bulk move section below.

## Paper source locations

The [paper collection](../../../atlas/archive/004_cognitive_warfare_and_limits_of_knowing/README.md) now separates manuscripts from [source editions](../../../atlas/archive/004_cognitive_warfare_and_limits_of_knowing/reading_guide.md). Earlier receipt paths under the old numbered paper directories identify the same files within those source editions. The five [OWE-8032 Lean references](source/lean4_owed_OWE-8032) are stored here with the migration evidence. Their port remains owed.

## Rust workspace relocation

The [perception-divergence](../../../code/rust/src/divergence/Cargo.toml) and [code manipulation arena](../../../code/rust/src/code_manipulation/Cargo.toml) packages retain their libraries, CLIs and integration suites. Run both from the repository root with `cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p perception-divergence -p code_manipulation`. The original source inventory records the paths in the source repository.

The [inquiry-boundary package](../../../code/rust/src/cognitive_warfare/Cargo.toml) moved from the standalone Omega package at Git tree `c04693201e00e33168b78e1cf6edbdbc33a180be`. Cargo lists the same 76 target names, kinds and package-relative source paths. The [workspace lockfile](../../../code/rust/Cargo.lock) now controls builds. The [standalone lockfile](standalone.Cargo.lock) preserves the previous resolution. The workspace uses its existing versions of itoa (1.0.18), quote (1.0.40), and syn (3.0.9) in place of 1.0.19, 1.0.47, and 3.0.10 respectively.

The [three Rust CI gates](../../../operations/cicd/gates.toml) select the existing integration tests by package. The DAG runner uses the same workspace package for each registered test. Historical receipts and the November 17 inventory below describe their original runs.

On 2026-11-20 the three CI gates passed all 69 tests across 15 targets. The two additional integration targets `finite_decisions` and `blind_source_strong_control` passed all 14 tests. These runs used `cargo test --offline --locked --jobs 1 --manifest-path code/rust/Cargo.toml -p inquiry-boundary` with the named test targets. The three `checks_g03` validator unit tests passed with the same flags and `--lib validate::tests::`. The DAG validator ran in its default structural mode. The proof-obligation integration test that invokes Lean was outside this verification run.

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
| M16 | synthetic trials and repository audit | registered as DER-10563..DER-10567 (LEAN4_AND_RUST_VERIFIED) and OWE-8031 (owed) |
| M17 | claim graph, catalogue, and axiom census | registered as DER-10568 (owed) |
| M18 | observer editions, Bell replay, and obligation fixtures | registered as DER-10569 (owed) |
| M19 | report memory, admission, and comparison horizons | registered as DER-10570 (owed) |
| M20 | query and intervention planning | registered as DER-10571 (owed) |
| M21 | deficiency and recovery certificates | registered as DER-10572 (owed) |
| M22 | gluing, cycles, and cochain repair | registered as DER-10573 (owed) |
| M23 | programme claim ledger and experiments | registered as DER-10574 (owed) |
| M24 | plans, budgets, and self-step | registered as DER-10575 (LEAN4_AND_RUST_VERIFIED) |
| M25 | integer loss and rational profile defect | registered as DER-10576 (LEAN4_AND_RUST_VERIFIED); Rat Lean owed at OWE-8032 |
| M26 | cycle, CHSH, click, and pairwise obstruction | registered as DER-10577 (LEAN4_AND_RUST_VERIFIED); Rat Lean owed at OWE-8032 |
| M27 | cochain exactness and section gluing | registered as DER-10578 (LEAN4_AND_RUST_VERIFIED); Rat Lean owed at OWE-8032 |
| M28 | report words, ranking, stopping, and latency | registered as DER-10579 (LEAN4_AND_RUST_VERIFIED) |
| M29 | institution, inquiry, and perception divergence | registered as DER-10580 (LEAN4_AND_RUST_VERIFIED) |
| M30 | observer-context replay fixtures | registered as DER-10581 (owed) |
| M31 | institution replay fixtures | registered as DER-10582 (owed) |
| M32 | deception-correction replay fixtures | registered as DER-10583 (owed) |
| M33 | situated-practice replay fixtures | registered as DER-10584 (owed) |
| M34 | finite-cover replay fixtures | registered as DER-10585 (owed) |
| M35 | archive reading and owed-node census | registered as DER-10586 (owed) |



## Bulk move, 2026-11-17

Source: cognitive_warfare@75e7487a. Every M16..M35 row in source_receipts.md now says where its file went.

- Lean: 23 files in lean4/CognitiveWarfare/Source/, lean_lib CognitiveWarfareSource. Ported from 4.35 to 4.33 with three name shims (if_pos, if_neg, dif_pos) and a Max instance. Classical.choice was removed from all 1,994 constants, so every axiom is propext or Quot.sound. Some theorems gained decidability hypotheses, listed in the PR. InstitutionsCore.lean is the Paper 002 Core.lean with Image as a quotient.
- Lean owed: WeightedProfileDefect, RationalChshGluing, BinaryCycleFeasibility, OneClickGluing and CochainExactness use core Rat and grind, which bring in Classical.choice. Their port to the Q rationals is owed at OWE-8032.
- Rust: the source crate is in code/cognitive_warfare (standalone, own Cargo.lock), and all 325 of its tests pass. Data paths point at dag/derivations/cw_migration/source. Four self-audit binaries of the old repository layout were not carried, and neither was tests/ranking_public_features.rs, which needs 13 MB of frozen publication evidence. Ten files use f64 (ranking, economics, canonical JSON, recorded_random). They are flagged for float review and are not solvers.
- Data: 618 fixtures, READMEs, programme docs and run records are in dag/derivations/cw_migration/source/, at their source paths without the leading dag/derivations/.
- Python: 6 files not carried. replay_observer_context.py has a Rust twin. The Bell next-20 replay and the papers 009-011 replay and test are ported to Rust (src/archived_lean.rs, src/papers_009_011/, bins replay_bell_neg_mass_next20 and replay_papers_009_011, tests/papers_009_011.rs, 23 tests). The bins reproduce the committed receipts and Lean axiom reports, which replace the old Python-to-Rust cross-checks. OWE-8033 records the port; tests/papers_009_011.rs is its Rust check, and it stays open in the DAG, because the validator records a discharge only through a DERIVED node with Lean theorems and none checks the port.
- Registration: the unused Std.Tactic import was dropped from MinimumRSI.lean, PairwiseGlobalObstruction.lean and ProofKnowledgeObligations.lean, so their receipts hash only Init imports. Institution.lean is not registered, because the crate pins its hash; it is owed at OWE-8034.
