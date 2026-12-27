# Deletion ledger — atlas/999_consolidation

Base: live main `dcf97bc1703a846237c51de9a7107deaf392af33` (re-pinned
2026-12-27). Every entry is **abort-if-differ**: execute the deletion only if
the file's blob at the landing head equals the base blob SHA below; if it
differs, stop and re-census. Deletions are ledgered here only — none were
executed by this pass. Jeremy's pins `6fe70d1f` / `d8dfa9a9` were content
references; all 32 source files were verified byte-identical (git blob SHA)
at the base above.

## A. Fully duplicate in atlas — delete

| Path | Base blob SHA | Surviving atlas location |
|---|---|---|
| `atlas/999_consolidation/lggr.md` | `6f72f14358220988a794f4a0dd790ee8b5bd791a` | Part A (ANA-005 paper, §§1–6, Stages A–D) = `atlas/ANA-098-LGGR-IX/paper.md` (diff: 46 of 190 lines, all header/link-path edits). Part B (monograph index): every volume's substance in `atlas/ANA-090-LGGR-I/paper.md` … `atlas/ANA-097-LGGR-VIII/paper.md` (spot-verified Vol. VII declaration-for-declaration against `ANA-096-LGGR-VII/paper.md`); series links in `atlas/ANA-098-LGGR-IX/README.md`. Part C (ANA-005 README): reading-order/level tables duplicate Part B and the ANA-098 README. |
| `atlas/999_consolidation/hidden_chord_square.md` | `f1da4ee88494b25d4f2d9f2b5a2c4251fa711def` | Pointer stubs only, by its own text ("not copied here"); content in `atlas/ANA-098-LGGR-IX/paper.md` §3 Stages A–D and (outside atlas) `dag/derivations/03_finite_obstruction/der_{338,339,340,342}_*.md`. |

## B. Absorbed into new ANA-006-COGOPS papers — delete after the papers land

| Path | Base blob SHA | Survivor |
|---|---|---|
| `atlas/999_consolidation/research_core.md` | `5cb7360096c2e08ac198146f3c9b5c32b17753ba` | `atlas/ANA-006-COGOPS/006_actors_intuition_institutions_and_witnessed_decisions/paper.md` Part I (100% substantive-line containment, machine-checked) |
| `atlas/999_consolidation/can intelligence stick and grow.md` | `3781a951e1e013102b21655aa2ada32b8ebe95e8` | COGOPS/006 `paper.md` Part II (link index superseded by the paper's structure) |
| `atlas/999_consolidation/institution.md` | `87647d2771906c92a0529557d63b31af0f8edaf5` | COGOPS/006 `paper.md` Part III (100% substantive-line containment, incl. the four 2026-11-16 `wo_008` notes absent from the dag/ twin) |
| `atlas/999_consolidation/crosswalk_19l57g1.md` | `c47fb979cccd9d44d079f65360d383af4247a5d5` | COGOPS/006 `paper.md` Appendix A |
| `atlas/999_consolidation/derivation_unit_taxonomy.md` | `f0b246f1d34853ab979c6b566201466262c2d81d` | COGOPS/006 `paper.md` Appendix B |
| `atlas/999_consolidation/sources.md` | `adef1a2b27c5ad3b107f451a65d9bd95ffabbff6` | COGOPS/006 `paper.md` Appendix C |
| `atlas/999_consolidation/claims.md` | `8c067ea25a0cb3293cb6f3f8fef9cf541b7fe43f` | COGOPS/006 `paper_claim_ledger.md` (both tables, IDs and statuses unchanged) |
| `atlas/999_consolidation/perception_divergence.md` | `e4325f5ccd69a26784550dfe2c291cc35ab7dc6a` | `atlas/ANA-006-COGOPS/007_institutional_vs_actor_perception_divergence/paper.md` (100% substantive-line containment) + its claim ledger |
| `atlas/999_consolidation/mergedtext.txt` | `75b9cb6589d6f761981f47bbb8658396833f4c3f` | `atlas/ANA-006-COGOPS/008_cognitive_warfare_exploit_matrix/paper.md` (all sections; only the all-caps title line was re-set as the paper title) + its claim ledger |

**Total ledgered: 11 files.** Held (21 files) are listed in REPORT.md §4 —
they are not duplicates, not paper material, or not coverage-proven, and
must not be deleted on this pass's evidence.
